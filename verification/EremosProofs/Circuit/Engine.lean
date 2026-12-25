import Eremos.Circuit.Engine
import EremosProofs.Circuit.Clauses

/-!
# The engine for circuits is sound

A refutation that the checker accepts says that no inputs satisfy some clauses, but the values of a
model of the problem would. It does not matter in which order the circuit was built, which terms and
facts were added, or how the refutation was found.
-/

namespace Eremos.Circuit

open Smtm

theorem Refutation.check_sound {p : Problem} (hp : p.wellFormed = true) {r : Refutation}
    (h : r.check p = true) {M : SmtModel} (hM : model_wf M) : ¬ p.True M := by
  intro htrue
  rw [Refutation.check, Bool.and_eq_true] at h
  exact refutes_sound h.1 hM (Cover.true_extend hp r.nodes htrue) h.2

theorem run_unsat {p : Problem} (hp : p.wellFormed = true) {limit : Nat}
    (h : run p (Context.of p) limit = .unsat) : ∀ M, model_wf M → ¬ p.True M := by
  intro M hM htrue
  unfold run at h
  split at h
  · next hrefuted =>
    have := (facts_hold hp hM htrue).1
    rw [show (facts p).isRefuted = true from hrefuted] at this
    cases this
  dsimp only at h
  generalize plan (Context.of p) _ = planner at h
  generalize (planner.context.problem.nodes.size != p.nodes.size) = hasNew at h
  split at h
  · cases h
  · cases h
  · cases h
  · next r _ =>
    split at h
    · split at h
      · next hright => exact r.check_sound hp hright hM htrue
      · cases h
    · next hopen =>
      rw [Bool.or_eq_true, not_or, Bool.not_eq_true] at hopen
      rw [hopen.1] at h
      simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · next hright => exact refutes_sound hp hM htrue hright
      · cases h

/-- This engine only suggests models. -/
theorem run_ne_sat {p : Problem} {t : Context} {limit : Nat} {m : Model} : run p t limit ≠ .sat m := by
  unfold run
  dsimp only
  repeat' split
  all_goals simp

end Eremos.Circuit
