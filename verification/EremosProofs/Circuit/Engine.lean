import Eremos.Circuit.Engine
import EremosProofs.Circuit.Clauses

/-!
# The engine for circuits is sound

A refutation that the checker accepts says that no inputs make the outputs right, but the values of a
model of the problem would. It does not matter in which order the circuit was built, or how the
refutation was found.
-/

namespace Eremos.Circuit

open Smtm

theorem run_unsat {p : Problem} (hp : p.wellFormed = true) {limit : Nat} (h : run p limit = .unsat) :
    ∀ M, model_wf M → ¬ p.True M := by
  intro M hM htrue
  unfold run at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  · cases h
  · split at h
    · next hrefuted =>
      have hknown := facts_hold hp hM htrue
      obtain ⟨a, ha⟩ := build_reads hp hM hknown (plan p (facts p))
      exact refutes_sound hrefuted (all_hold ha hknown)
    · cases h

/-- This engine only suggests models. -/
theorem run_ne_sat {p : Problem} {limit : Nat} {m : Model} : run p limit ≠ .sat m := by
  unfold run
  dsimp only
  repeat' split
  all_goals simp

end Eremos.Circuit
