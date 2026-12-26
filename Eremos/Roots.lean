import Eremos.Cover.Check

/-!
# Models with roots of polynomials

Only rational numbers can be written down in a `Model`, but `x * x = 2` has no such solution. What can be
checked is that there is one: a polynomial that is not positive at one end of an interval, and not
negative at the other, has a root in it. If all assertions hold whenever `x` is a root in the interval,
then they have a model.

Both parts are refutations: there is no `x` that is one of the ends where the sign is wrong, and no root
for which an assertion is false. So whatever refutes problems does the work, and
`verification/EremosProofs/Roots.lean` proves the rest.

There can be several roots, one after the other. The polynomial of each may depend on those before it,
and what is shown has to hold for all roots of these.
-/

namespace Eremos

/-- A constant that is a root of a polynomial, and the nodes that say so. -/
structure RootStep where
  name : String
  var : Nat
  poly : Nat
  lower : Rat
  upper : Rat
  /-- Whether the polynomial is not positive at the lower end, and not negative at the upper one. Otherwise
  it is the other way round. -/
  rises : Bool
  zero : Nat
  low : Nat
  high : Nat
  /-- The constant is the lower end, and the upper one. -/
  atLow : Nat
  atHigh : Nat
  /-- It is at least the lower end, and at most the upper one. -/
  above : Nat
  below : Nat
  /-- The polynomial is at most `0`, and at least `0`, and the negations of both. -/
  most : Nat
  least : Nat
  notMost : Nat
  notLeast : Nat
deriving Inhabited

namespace Roots

/-- Whether the nodes of a step say what they should. -/
def fits (q : Problem) (r : RootStep) : Bool :=
  let is (i : Nat) (n : Node) : Bool := q.nodes[i]? == some n
  decide (r.lower ≤ r.upper) && is r.var ⟨.const r.name .real, []⟩ && is r.zero ⟨.real 0, []⟩ &&
    is r.low ⟨.real r.lower, []⟩ && is r.high ⟨.real r.upper, []⟩ &&
    is r.atLow ⟨.eq, [r.var, r.low]⟩ && is r.atHigh ⟨.eq, [r.var, r.high]⟩ &&
    is r.above ⟨.realLe, [r.low, r.var]⟩ && is r.below ⟨.realLe, [r.var, r.high]⟩ &&
    is r.most ⟨.realLe, [r.poly, r.zero]⟩ && is r.least ⟨.realLe, [r.zero, r.poly]⟩ &&
    is r.notMost ⟨.not, [r.most]⟩ && is r.notLeast ⟨.not, [r.least]⟩

/-- What another value of a constant does to a term. -/
inductive Effect where
  | none
  /-- The term is a continuous function of it. -/
  | smooth
  | any
deriving DecidableEq

instance : Inhabited Effect := ⟨.none⟩

/-- The effect of the constant `x`, a real number, on an application, given those on the arguments. -/
def effectOn (x : String) (op : Op) (args : List Effect) : Effect :=
  if op = .const x .real then .smooth
  else if op.binds.isSome then .any
  else if args.all (· == .none) then .none
  else if (op = .realAdd ∨ op = .realMul) ∧ args.all (· != .any) then .smooth
  else .any

/-- The effect on each node. -/
def effects (q : Problem) (x : String) : Array Effect := q.fold (effectOn x)

/-- Whether a node is the conjunction of others. -/
def isConjunction (q : Problem) : Nat → List Nat → Bool
  | i, [a] => i == a
  | i, a :: rest => match q.nodes[i]? with
    | some ⟨.and, [b, c]⟩ => b == a && isConjunction q c rest
    | _ => false
  | _, [] => false

structure Certificate where
  /-- Nodes that the problem does not have. -/
  nodes : Array Node
  /-- Nodes that are true in the model that comes with this, and do not depend on the roots. -/
  known : List Nat
  steps : List RootStep
  /-- The conjunction of the assertions, and its negation. -/
  all : Nat
  wrong : Nat

section

variable (refute : Problem → Bool)

/-- Whether no model makes these nodes true. -/
def claim (q : Problem) (nodes : List Nat) : Bool :=
  let q := { q with asserts := nodes.toArray }
  q.wellFormed && refute q

/-- Check the steps, given what is known to hold. -/
def checkSteps (q : Problem) (wrong : Nat) : (steps : List RootStep) → (known : List Nat) → Bool
  | [], known => claim refute q (wrong :: known)
  | r :: steps, known =>
    let effects := effects q r.name
    let has (i : Nat) (e : Effect) : Bool := effects.getD i .none == e
    fits q r && known.all (has · .none) && (has r.poly .smooth || has r.poly .none) &&
      claim refute q (r.atLow :: (if r.rises then r.notMost else r.notLeast) :: known) &&
      claim refute q (r.atHigh :: (if r.rises then r.notLeast else r.notMost) :: known) &&
      checkSteps q wrong steps (r.above :: r.below :: r.most :: r.least :: known)

/-- Whether the problem has a model that differs from `m` only in the roots. -/
def Certificate.check (c : Certificate) (p : Problem) (m : Model) : Bool :=
  let q := p.extend c.nodes
  let values := q.values m
  m.proper && q.wellFormed && c.known.all (fun i => values.getD i none == some (.bool true)) &&
    isConjunction q c.all p.asserts.toList && q.nodes[c.wrong]? == some ⟨.not, [c.all]⟩ &&
    checkSteps refute q c.wrong c.steps c.known

end

end Roots

end Eremos
