import Batteries.Lean.LawfulMonad
import Eremos.Traced

/-!
# Telling events changes nothing

An engine tells events while it works (`Eremos/Traced.lean`). The theorems are about the result
without them. `run_eq` says that this is also what the program gets, whatever it does with an event.
-/

namespace Eremos.Traced

@[simp] theorem result_pure (a : α) : (pure a : Traced α).result = a := rfl

@[simp] theorem result_tell (e : Event) : (Eremos.tell e).result = () := rfl

@[simp] theorem result_bind (x : Traced α) (f : α → Traced β) : (x >>= f).result = (f x.result).result := by
  change (x.bind f).result = _
  induction x with
  | done a => rfl
  | tell e next ih => exact ih ()

/-- All events, in their order. -/
def events : Traced α → List Event
  | .done _ => []
  | .tell e next => e :: (next ()).events

/-- To run a computation is to do something with each of its events, and then to return its result. -/
theorem run_eq [Monad m] [LawfulMonad m] (f : Event → m Unit) (x : Traced α) :
    x.run f = (do x.events.forM f; pure x.result) := by
  induction x with
  | done a => simp [run, events, result]
  | tell e next ih => simp [run, events, result, ih ()]

/-- The program prints and counts events in `IO`. -/
example (f : Event → IO Unit) (x : Traced α) : x.run f = (do x.events.forM f; pure x.result) := run_eq f x

end Eremos.Traced
