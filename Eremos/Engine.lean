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
  steps : Nat := 100000000

structure Engine where
  name : String
  /-- The problem is well-formed. -/
  run : Problem → Limits → Result

end Eremos
