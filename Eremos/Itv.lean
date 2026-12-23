/-!
# Integer intervals

An interval may be unbounded on either side. `verification/EremosProofs/Itv.lean`
proves that each operation returns an interval that contains every result.
-/

namespace Eremos

/-- The integers from `lo` to `hi`. A missing bound is infinite. -/
structure Itv where
  lo : Option Int := none
  hi : Option Int := none
deriving DecidableEq, Repr, Inhabited

namespace Itv

def top : Itv := {}
def point (n : Int) : Itv := ⟨some n, some n⟩
def atLeast (n : Int) : Itv := ⟨some n, none⟩
def atMost (n : Int) : Itv := ⟨none, some n⟩

/-- Combine two bounds, where a missing one is infinite. -/
def tighter (f : Int → Int → Int) : Option Int → Option Int → Option Int
  | some a, some b => some (f a b)
  | some a, none => some a
  | none, b => b

def inter (I J : Itv) : Itv := ⟨tighter max I.lo J.lo, tighter min I.hi J.hi⟩

def isEmpty : Itv → Bool
  | ⟨some l, some h⟩ => h < l
  | _ => false

/-- The only member, if there is exactly one. -/
def point? : Itv → Option Int
  | ⟨some l, some h⟩ => if l = h then some l else none
  | _ => none

/-- Combine two bounds that must both exist. -/
def both (f : Int → Int → Int) : Option Int → Option Int → Option Int
  | some a, some b => some (f a b)
  | _, _ => none

/-- The smallest interval that contains both. -/
def hull (I J : Itv) : Itv := ⟨both min I.lo J.lo, both max I.hi J.hi⟩

def add (I J : Itv) : Itv := ⟨both (· + ·) I.lo J.lo, both (· + ·) I.hi J.hi⟩

def neg (I : Itv) : Itv := ⟨I.hi.map (- ·), I.lo.map (- ·)⟩

def sub (I J : Itv) : Itv := I.add J.neg

/-- The products of `k` and a member. -/
def scale (k : Int) (I : Itv) : Itv :=
  if k = 0 then point 0
  else if 0 < k then ⟨I.lo.map (k * ·), I.hi.map (k * ·)⟩
  else ⟨I.hi.map (k * ·), I.lo.map (k * ·)⟩

/-- The integers whose product with `k` is a member, for `k ≠ 0`. -/
def unscale (k : Int) (I : Itv) : Itv :=
  if 0 < k then ⟨I.lo.map fun l => -(-l / k), I.hi.map (· / k)⟩
  else ⟨I.hi.map fun h => -(h / -k), I.lo.map fun l => -l / -k⟩

def mul (I J : Itv) : Itv :=
  match I, J with
  | ⟨some a, some b⟩, ⟨some c, some d⟩ =>
    ⟨some (min (min (a * c) (a * d)) (min (b * c) (b * d))),
      some (max (max (a * c) (a * d)) (max (b * c) (b * d)))⟩
  | I, J =>
    match I.point?, J.point? with
    | some k, _ => J.scale k
    | _, some k => I.scale k
    | _, _ =>
      match I.lo, J.lo with
      | some a, some c => if 0 ≤ a ∧ 0 ≤ c then atLeast (a * c) else top
      | _, _ => top

/-- The quotients of members by `k`, for `k ≠ 0`. -/
def div (I : Itv) (k : Int) : Itv :=
  if 0 < k then ⟨I.lo.map (· / k), I.hi.map (· / k)⟩
  else ⟨I.hi.map (· / k), I.lo.map (· / k)⟩

/-- The members modulo `m`, for `m > 0`, if they all have the same quotient. -/
def wrap (m : Int) (I : Itv) : Itv :=
  match I with
  | ⟨some l, some h⟩ => if l / m = h / m then ⟨some (l % m), some (h % m)⟩ else top
  | _ => top

/-- An interval that contains every member other than `n`. -/
def without (I : Itv) (n : Int) : Itv :=
  if I.lo = some n then atLeast (n + 1)
  else if I.hi = some n then atMost (n - 1)
  else top

/-! A Boolean is `0` or `1`. -/

/-- Every member is at least `1`. -/
def isTrue (I : Itv) : Bool :=
  match I.lo with
  | some l => 1 ≤ l
  | none => false

/-- Every member is at most `0`. -/
def isFalse (I : Itv) : Bool :=
  match I.hi with
  | some h => h ≤ 0
  | none => false

end Itv

end Eremos
