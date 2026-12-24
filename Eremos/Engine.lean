import Eremos.Problem

/-!
# Engines

An engine takes a problem and answers it, or gives up. How it works is its own
business. What it owes is a proof that when it answers `unsat`, no model makes the
assertions true (`Engine.Sound`, in `verification/EremosProofs/Correct.lean`).

An engine owes nothing for `sat`: the solver evaluates the problem in the model it
returns, and does not believe a model that fails.
-/

namespace Eremos

inductive Result where
  | sat (model : Model)
  | unsat
  | unknown (reason : String)
deriving Inhabited

/-- How much work an engine may do. The unit is the engine's own, but the answer
must depend on nothing else, such as the time taken. -/
structure Limits where
  steps : Nat := 10000000000
  /-- The name of the only engine to use, if not all of them. -/
  engine : Option String := none

structure Engine where
  name : String
  /-- How many steps to do in the first round (`solve`). -/
  first : Nat
  /-- After how many steps it is not worth going on. -/
  most : Nat := ({} : Limits).steps
  /-- Whether there is any use in running it on a problem. -/
  handles : Problem → Bool := fun _ => true
  /-- The problem is well-formed. -/
  run : Problem → Limits → Result

end Eremos
