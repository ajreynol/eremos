import Eremos.Proof

/-!
# Computations that tell what they do

An engine is a pure function, so it cannot print anything. Instead, it returns a `Traced` claim: a
computation that stops now and then to tell an `Event`, and goes on when it is asked to. The program prints
and counts each event when it comes, so this also works for a search that never ends.

Nothing depends on the events: `Traced.result` is what comes out, and the theorems are about that.
`verification/EremosProofs/Traced.lean` proves that the program gets the same, whatever it does with them.
-/

namespace Eremos

inductive Phase where
  /-- An engine starts. All events until it finishes are about it. -/
  | start
  | finish
  /-- Something begins that takes time, or is just worth saying. -/
  | note
  /-- A part of an engine has worked since the event before. -/
  | did
deriving BEq

/-- What an engine tells while it works. -/
structure Event where
  phase : Phase := .did
  /-- The name of the engine, or of the part of it that this is about. -/
  part : String
  /-- What only the trace shows, each with a name. -/
  words : List (String × String) := []
  /-- Numbers with their names. The statistics of an engine are their sums. -/
  counts : List (String × Nat) := []
  /-- The same, but the statistics also say how much of the sum each part has. -/
  shares : List (String × Nat) := []
  /-- This is about a search inside another one. It counts, but the trace leaves it out. -/
  inner : Bool := false
  /-- Why the problem is unsatisfiable, if that is what the engine has just found. It is only worked out for
  whoever wants to print it. -/
  proof : Option (Unit → Proof) := none

/-- A computation that tells events on the way. -/
inductive Traced (α : Type) where
  | done (a : α)
  | tell (e : Event) (next : Unit → Traced α)

namespace Traced

instance [Inhabited α] : Inhabited (Traced α) := ⟨.done default⟩

protected def bind : Traced α → (α → Traced β) → Traced β
  | .done a, f => f a
  | .tell e next, f => .tell e fun _ => (next ()).bind f

instance : Monad Traced where
  pure := .done
  bind := .bind

/-- What the computation gives, without the events. -/
def result : Traced α → α
  | .done a => a
  | .tell _ next => (next ()).result

/-- Go through the computation, and do something with each event when it comes. -/
@[specialize] def run [Monad m] (f : Event → m Unit) : Traced α → m α
  | .done a => pure a
  | .tell e next => do
    f e
    (next ()).run f

end Traced

/-- Tell an event. What it says is worked out before, so the time until then is that of its part. -/
def tell (e : Event) : Traced Unit := .tell e fun _ => .done ()

/-- What has been done since the last time that the totals were `told`.

These have to be in the state of a search. A program that takes them from an old state after the search
keeps that state, so the search copies it. The compiler can move code to there. -/
def since (told totals : List (String × Nat)) : List (String × Nat) :=
  if told.isEmpty then totals else totals.zipWith (fun (name, n) (_, m) => (name, n - m)) told

end Eremos
