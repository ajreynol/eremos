import Eremos.Itv

/-!
# Domains

A domain describes a set of values that a term may have. `any` says nothing, and is
the domain of a term of a sort that has no description yet. So a rule or an engine
that does not know a sort still works, and learns nothing about its terms.

To describe the values of another sort, such as the constructors that a term of a
datatype may have, add a constructor here and extend the operations. The proofs
about them are in `verification/EremosProofs/Dom.lean`.
-/

namespace Eremos

inductive Dom where
  | any
  /-- A Boolean or an integer in an interval, where a Boolean is `0` or `1`. -/
  | num (I : Itv)
deriving DecidableEq, Repr, Inhabited

namespace Dom

/-- An interval with the numbers in the domain. -/
def itv : Dom → Itv
  | any => .top
  | num I => I

/-- The Boolean `b`. -/
def bool (b : Bool) : Dom := .num (.point (if b then 1 else 0))

/-- A domain with no value. -/
def empty : Dom := .num ⟨some 1, some 0⟩

def isEmpty : Dom → Bool
  | any => false
  | num I => I.isEmpty

/-- The values in both. -/
def meet : Dom → Dom → Dom
  | any, d => d
  | d, any => d
  | num I, num J => num (I.inter J)

/-- A domain with the values in either. -/
def join : Dom → Dom → Dom
  | num I, num J => num (I.hull J)
  | _, _ => any

/-- The only value, as a number, if there is exactly one. -/
def point? : Dom → Option Int
  | any => none
  | num I => I.point?

/-- A domain with the values of `d` other than the number `n`. -/
def without (d : Dom) (n : Int) : Dom :=
  match d with
  | any => any
  | num I => num (I.without n)

/-- A domain with the values of `within` that are not in `d`. -/
def complement (within d : Dom) : Dom :=
  match within, d with
  | num I, num J =>
    if J.lo.all fun l => I.lo.any (l ≤ ·) then
      match J.hi with
      | some h => num (.atLeast (h + 1))
      | none => empty
    else if J.hi.all fun h => I.hi.any (· ≤ h) then
      match J.lo with
      | some l => num (.atMost (l - 1))
      | none => empty
    else any
  | _, _ => any

/-! ## For searching

Nothing is proven about these. -/

def subset : Dom → Dom → Bool
  | _, any => true
  | any, _ => false
  | num I, num J =>
    (J.lo.all fun l => I.lo.any (l ≤ ·)) && (J.hi.all fun h => I.hi.any (· ≤ h)) || I.isEmpty

/-- Whether two domains that are not empty have no value in common. -/
def disjoint : Dom → Dom → Bool
  | num I, num J =>
    let below (h l : Option Int) := match h, l with
      | some h, some l => decide (h < l)
      | _, _ => false
    below I.hi J.lo || below J.hi I.lo
  | _, _ => false

/-- Split a domain into facts: domains whose meet is `d`, and whose complement is
exact. An explanation can then use some of them and not the others. -/
def facts : Dom → List Dom
  | any => []
  | num I => (I.lo.map (num ∘ .atLeast)).toList ++ (I.hi.map (num ∘ .atMost)).toList

/-- The domain `new`, which is part of `old`, but with the bounds of `old` where those
of `new` are more than `limit` from `0`. -/
def clip (limit : Nat) (old new : Dom) : Dom :=
  let keep (b b' : Option Int) := if b'.any (·.natAbs > limit) then b else b'
  match old, new with
  | num I, num J => num ⟨keep I.lo J.lo, keep I.hi J.hi⟩
  | _, _ => new

/-- A weaker version of a fact, by a distance that grows with `n`, if it has one. -/
def relax (n : Int) : Dom → Option Dom
  | num ⟨some l, none⟩ => some (num (.atLeast (l - n)))
  | num ⟨none, some h⟩ => some (num (.atMost (h + n)))
  | _ => none

end Dom

end Eremos
