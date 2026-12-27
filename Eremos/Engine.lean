import Eremos.Problem
import Eremos.Traced

/-!
# Engines

An engine takes a problem and answers it, or gives up. How it works is its own
business. What it owes is a proof that its claims are right (`Engine.Sound`, in
`verification/EremosProofs/Correct.lean`).

It should also tell what it does (`Traced`), so that somebody can see why a problem takes long or is
not solved. [`docs/output.md`](../docs/output.md) lists what the engines tell.

It owes nothing for a model that it only suggests: the solver evaluates the problem in
that model, and does not believe a model that fails. Quantifiers cannot be evaluated, so
an engine has to prove that they hold.
-/

namespace Eremos

inductive Result where
  | sat (model : Model)
  | unsat
  | unknown (reason : String)
deriving Inhabited

/-- What an engine says about a problem. -/
inductive Claim where
  /-- No model makes the assertions true. -/
  | unsat
  /-- The assertions are true in this model. -/
  | sat (model : Model)
  /-- They may be, so the solver has to evaluate them. -/
  | candidate (model : Model)
  | unknown (reason : String)
  /-- More steps would not help. -/
  | hopeless (reason : String)
deriving Inhabited

/-- How much work an engine may do. The unit is the engine's own, but the answer
must depend on nothing else, such as the time taken. -/
structure Limits where
  steps : Nat := 10000000000
  /-- The name of the only engine to use, if not all of them. -/
  engine : Option String := none

structure Engine where
  name : String
  /-- How many steps to do in the first round (`solve`), so more if a problem is likely to need this
  engine. -/
  first : Problem → Nat
  /-- After how many steps it is not worth going on. -/
  most : Nat := ({} : Limits).steps
  /-- Whether there is any use in running it on a problem. -/
  handles : Problem → Bool := fun _ => true
  /-- The problem is well-formed. -/
  run : Problem → Limits → Traced Claim

end Eremos
