import Eremos.Bits
import Eremos.Itv
import Eremos.Span
import Eremos.TextSet

/-!
# Domains

A domain describes a set of values that a term may have. `any` says nothing, and is
the domain of a term of a sort that has no description yet. So a rule or an engine
that does not know a sort still works, and learns nothing about its terms.

To describe the values of another sort, add a constructor here and extend the
operations. The proofs about them are in `verification/EremosProofs/Dom.lean`.
-/

namespace Eremos

inductive Dom where
  | any
  /-- A value that stands for a number in an interval with these bits. A Boolean is `0`
  or `1`, and a bit-vector is its value without a sign. Of an integer, no bits are ever
  known. Of a bit-vector of width `w`, it is always known that bit `w` is zero. -/
  | num (I : Itv) (bits : Bits := {})
  /-- A value of a datatype that one of these constructors builds. Bit `c` stands for the
  constructor with index `c`. The datatype has `size` constructors, which is a hint for
  `facts`. -/
  | oneOf (size constructors : Nat)
  /-- A real number in an interval. -/
  | real (S : Span)
  /-- A string in a set. -/
  | text (S : TextSet)
deriving DecidableEq, Repr, Inhabited

namespace Dom

/-- An interval with the numbers in the domain. -/
def itv : Dom → Itv
  | num I _ => I
  | _ => .top

/-- An interval with the real numbers in the domain. -/
def span : Dom → Span
  | real S => S
  | _ => .top

/-- Bits that the numbers in the domain have. -/
def bits : Dom → Bits
  | num _ b => b
  | _ => {}

/-- The Boolean `b`. -/
def bool (b : Bool) : Dom := .num (.point (if b then 1 else 0))

/-- A domain with no value. -/
def empty : Dom := .num ⟨some 1, some 0⟩

def isEmpty : Dom → Bool
  | any => false
  | num I b => I.isEmpty || b.isEmpty
  | oneOf _ s => s == 0
  | real S => S.isEmpty
  | text _ => false

/-- The values in both. -/
def meet : Dom → Dom → Dom
  | any, d => d
  | d, any => d
  | num I b, num J c => num (I.inter J) (b.meet c)
  | oneOf n s, oneOf _ t => oneOf n (s &&& t)
  | real S, real T => real (S.inter T)
  | text S, text T => match S.inter T with
    | some S => text S
    | none => empty
  | _, _ => empty

/-- A domain with the values in either. -/
def join : Dom → Dom → Dom
  | num I b, num J c => num (I.hull J) (b.join c)
  | oneOf n s, oneOf _ t => oneOf n (s ||| t)
  | real S, real T => real (S.hull T)
  | text S, text T => text (S.join T)
  | _, _ => any

/-- The only value, as a number, if there is exactly one. -/
def point? : Dom → Option Int
  | num I _ => I.point?
  | _ => none

/-- The only value, if that is a string. -/
def text? : Dom → Option Text
  | text (.only s) => some s
  | _ => none

/-- Both domains have exactly one value, and for terms of one sort it is the same. -/
def samePoint : Dom → Dom → Bool
  | num I _, num J _ => I.point?.isSome && I.point? == J.point?
  | real S, real T => S.point?.isSome && S.point? == T.point?
  | text (.only s), text (.only t) => s == t
  | _, _ => false

/-- A domain with the values of `d` other than the number `n`. -/
def without (d : Dom) (n : Int) : Dom :=
  match d with
  | num I _ => num (I.without n)
  | d => d

/-- A domain with the values of `within` that are not in `d`. -/
def complement (within d : Dom) : Dom :=
  match within, d with
  | num I b, num J c =>
    let above := J.lo.all fun l => I.lo.any (l ≤ ·)
    let below := J.hi.all fun h => I.hi.any (· ≤ h)
    -- The bits that `d` adds.
    let (ones, zeros) := (Bits.diff c.ones b.ones, Bits.diff c.zeros b.zeros)
    if ones = 0 ∧ zeros = 0 then
      if above then
        match J.hi with
        | some h => num (.atLeast (h + 1))
        | none => empty
      else if below then
        match J.lo with
        | some l => num (.atMost (l - 1))
        | none => empty
      else any
    else if above && below && ones &&& zeros == 0 && ones ||| zeros == 2 ^ (ones ||| zeros).log2 then
      num .top ⟨zeros, ones⟩
    else any
  | oneOf n s, oneOf _ t => oneOf n (Bits.diff s t)
  | real S, real T =>
    if T.lo.all (S.within · false) then
      match T.hi with
      | some h => real ⟨some h.opposite, none⟩
      | none => empty
    else if T.hi.all (S.within · true) then
      match T.lo with
      | some l => real ⟨none, some l.opposite⟩
      | none => empty
    else any
  | text _, text T => match T with
    | .only s => text (.except [s])
    | .except [s] => text (.only s)
    | .except [] => empty
    | .except _ => any
  | _, _ => any

/-- What the interval and the bits of a bit-vector imply about each other. -/
def reduce : Dom → Dom
  | num ⟨some l, some h⟩ b =>
    let w := b.zeros.log2
    if b.zeros = 0 ∨ l < 0 ∨ h.toNat ≥ 2 ^ w then any
    else
      let b := b.between w l.toNat h.toNat w
      num ⟨some b.ones, some (b.greatest w)⟩ b
  | _ => any

/-! ## For searching

Nothing is proven about these. -/

/-- The only value of a domain, or its constructor. -/
inductive Single where
  | int (n : Int)
  | constructor (c : Nat)
  | real (q : Rat)
  | text (s : Text)
deriving BEq, Hashable, Repr, Inhabited

/-- The only value, or the only constructor. For different values of one sort, these are
different. -/
def single? : Dom → Option Single
  | num I _ => I.point?.map .int
  | oneOf _ s => if s != 0 && s == 2 ^ s.log2 then some (.constructor s.log2) else none
  | real S => S.point?.map .real
  | text (.only s) => some (.text s)
  | text (.except _) | any => none

def subset : Dom → Dom → Bool
  | _, any => true
  | num I b, num J c =>
    (J.lo.all fun l => I.lo.any (l ≤ ·)) && (J.hi.all fun h => I.hi.any (· ≤ h)) &&
      b.ones &&& c.ones == c.ones && b.zeros &&& c.zeros == c.zeros || I.isEmpty || b.isEmpty
  | oneOf _ s, oneOf _ t => s &&& t == s
  | real S, real T => T.lo.all (S.within · false) && T.hi.all (S.within · true) || S.isEmpty
  | text S, text T => S.subset T
  | d, _ => d.isEmpty

/-- Whether two domains that are not empty have no value in common. -/
def disjoint : Dom → Dom → Bool
  | num I b, num J c =>
    let below (h l : Option Int) := match h, l with
      | some h, some l => decide (h < l)
      | _, _ => false
    below I.hi J.lo || below J.hi I.lo || b.ones &&& c.zeros != 0 || b.zeros &&& c.ones != 0
  | oneOf _ s, oneOf _ t => s &&& t == 0
  | real S, real T => (S.inter T).isEmpty
  | text S, text T => S.disjoint T
  | _, _ => false

/-- Whether the domain allows a number. -/
def has (d : Dom) (n : Int) : Bool :=
  match d with
  | any | oneOf _ _ | real _ | text _ => true
  | num I b => (I.lo.all (· ≤ n)) && (I.hi.all (n ≤ ·)) &&
      b.ones &&& n.toNat == b.ones && b.zeros &&& n.toNat == 0

/-- Split a domain into facts: domains whose meet is `d`, and whose complement is
exact. An explanation can then use some of them and not the others. If two domains together
imply a fact, then one of them does. -/
def facts : Dom → List Dom
  | any => []
  | oneOf n s =>
    ((List.range n).filter (!s.testBit ·)).map fun c => oneOf n (Bits.diff (Bits.mask n) (2 ^ c))
  | num I b =>
    (I.lo.map (num <| .atLeast ·)).toList ++ (I.hi.map (num <| .atMost ·)).toList ++
      (Bits.split b.ones).map (num .top ⟨·, 0⟩) ++ (Bits.split b.zeros).map (num .top ⟨0, ·⟩)
  | real S =>
    (S.lo.map fun l => real ⟨some l, none⟩).toList ++ (S.hi.map fun h => real ⟨none, some h⟩).toList
  | text (.only s) => [text (.only s)]
  | text (.except S) => S.map fun s => text (.except [s])

/-- Whether the complement of a domain is exact. -/
def hasOpposite (d : Dom) : Bool := d matches .oneOf .. || d.facts.length == 1

/-- The domain `new`, which is part of `old`, but with the bounds of `old` where those
of `new` are more than `limit` from `0`. -/
def clip (limit : Nat) (old new : Dom) : Dom :=
  let keep (b b' : Option Int) := if b'.any (·.natAbs > limit) then b else b'
  match old, new with
  | num I _, num J c => num ⟨keep I.lo J.lo, keep I.hi J.hi⟩ c
  | _, _ => new

/-- A weaker version of a fact, by a distance that grows with `n`, if it has one. -/
def relax (n : Int) : Dom → Option Dom
  | num ⟨some l, none⟩ ⟨0, 0⟩ => some (num (.atLeast (l - n)))
  | num ⟨none, some h⟩ ⟨0, 0⟩ => some (num (.atMost (h + n)))
  | real ⟨some l, none⟩ => some (real ⟨some { l with value := l.value - n }, none⟩)
  | real ⟨none, some h⟩ => some (real ⟨none, some { h with value := h.value + n }⟩)
  | _ => none

end Dom

end Eremos
