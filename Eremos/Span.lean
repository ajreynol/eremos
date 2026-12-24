import Eremos.Itv

/-!
# Intervals of real numbers

The ends are rational numbers, and each may be outside. `verification/EremosProofs/Span.lean`
proves that each operation returns an interval that contains every result.
-/

namespace Eremos

/-- An end of an interval. -/
structure Limit where
  value : Rat
  /-- Whether the number itself is outside. -/
  strict : Bool := false
deriving DecidableEq, Repr, Inhabited, Hashable

namespace Limit

/-- Every number that is within the lower end `b` is within the lower end `a`. -/
def below (a b : Limit) : Bool := a.value < b.value || a.value == b.value && (!a.strict || b.strict)

/-- Every number that is within the upper end `b` is within the upper end `a`. -/
def above (a b : Limit) : Bool := b.value < a.value || a.value == b.value && (!a.strict || b.strict)

/-- The end of the numbers that this one leaves out, on the other side. -/
def opposite (a : Limit) : Limit := ⟨a.value, !a.strict⟩

/-- The same end, without the number itself. -/
def «open» (a : Limit) : Limit := { a with strict := true }

def add (a b : Limit) : Limit := ⟨a.value + b.value, a.strict || b.strict⟩

def scale (k : Rat) (a : Limit) : Limit := ⟨k * a.value, a.strict⟩

end Limit

/-- The real numbers from `lo` to `hi`. A missing end is infinite. -/
structure Span where
  lo : Option Limit := none
  hi : Option Limit := none
deriving DecidableEq, Repr, Inhabited

namespace Span

def top : Span := {}
def point (q : Rat) : Span := ⟨some { value := q }, some { value := q }⟩

/-- Combine two ends, where a missing one is infinite. -/
def tighter (f : Limit → Limit → Limit) : Option Limit → Option Limit → Option Limit
  | some a, some b => some (f a b)
  | some a, none => some a
  | none, b => b

/-- Combine two ends that must both exist. -/
def both (f : Limit → Limit → Limit) : Option Limit → Option Limit → Option Limit
  | some a, some b => some (f a b)
  | _, _ => none

def inter (S T : Span) : Span :=
  ⟨tighter (fun a b => if a.below b then b else a) S.lo T.lo,
    tighter (fun a b => if a.above b then b else a) S.hi T.hi⟩

/-- The smallest interval that contains both. -/
def hull (S T : Span) : Span :=
  ⟨both (fun a b => if a.below b then a else b) S.lo T.lo,
    both (fun a b => if a.above b then a else b) S.hi T.hi⟩

def isEmpty : Span → Bool
  | ⟨some l, some h⟩ => h.value < l.value || h.value == l.value && (l.strict || h.strict)
  | _ => false

/-- The only member, if there is exactly one. -/
def point? : Span → Option Rat
  | ⟨some ⟨l, false⟩, some ⟨h, false⟩⟩ => if l = h then some l else none
  | _ => none

def add (S T : Span) : Span := ⟨both .add S.lo T.lo, both .add S.hi T.hi⟩

/-- The products of `k` and a member. -/
def scale (k : Rat) (S : Span) : Span :=
  if k = 0 then point 0
  else if 0 < k then ⟨S.lo.map (·.scale k), S.hi.map (·.scale k)⟩
  else ⟨S.hi.map (·.scale k), S.lo.map (·.scale k)⟩

def mul (S T : Span) : Span :=
  match S.point?, T.point? with
  | some k, _ => T.scale k
  | _, some k => S.scale k
  | _, _ => top

/-- An interval that contains every member other than `q`. -/
def without (S : Span) (q : Rat) : Span :=
  if S.lo = some { value := q } then ⟨some ⟨q, true⟩, none⟩
  else if S.hi = some { value := q } then ⟨none, some ⟨q, true⟩⟩
  else top

/-- The integers in an interval, as real numbers. -/
def ofItv (I : Itv) : Span :=
  ⟨I.lo.map fun (l : Int) => { value := l }, I.hi.map fun (h : Int) => { value := h }⟩

/-- The least integer that is within a lower end. -/
def least (l : Limit) : Int := if l.strict then l.value.floor + 1 else -(-l.value).floor

/-- The greatest integer that is within an upper end. -/
def greatest (h : Limit) : Int := if h.strict then -(-h.value).floor - 1 else h.value.floor

/-- An interval with every integer in this one. -/
def integers (S : Span) : Itv := ⟨S.lo.map least, S.hi.map greatest⟩

/-- An interval with the members, rounded down. -/
def floors (S : Span) : Itv := ⟨S.lo.map (·.value.floor), S.hi.map greatest⟩

/-- A member that is close to `q`, if there is one. -/
def closest (S : Span) (q : Rat) : Rat :=
  let above := S.lo.all fun l => l.value < q || l.value == q && !l.strict
  let below := S.hi.all fun h => q < h.value || q == h.value && !h.strict
  if above && below then q
  else match S.lo, S.hi with
    | some l, some h =>
      if !above && !l.strict then l.value
      else if !below && !h.strict then h.value
      else (l.value + h.value) / 2
    | some l, none => if l.strict then l.value + 1 else l.value
    | none, some h => if h.strict then h.value - 1 else h.value
    | none, none => q

/-- Every member of `S` is at most every member of `T`. -/
def atMost (S T : Span) : Bool :=
  match S.hi, T.lo with
  | some h, some l => h.value ≤ l.value
  | _, _ => false

/-- Every member of `S` is less than every member of `T`. -/
def lessThan (S T : Span) : Bool := isEmpty ⟨T.lo, S.hi⟩ && T.lo.isSome && S.hi.isSome

/-- Every member is within the end `l`, an upper one if `upper`. -/
def within (S : Span) (l : Limit) (upper : Bool) : Bool :=
  if upper then S.hi.any l.above else S.lo.any l.below

end Span

end Eremos
