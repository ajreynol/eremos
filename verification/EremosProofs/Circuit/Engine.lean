import Eremos.Circuit.Engine
import EremosProofs.Circuit.Clauses
import EremosProofs.Traced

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
    (h : (run p (Context.of p) limit).result = .unsat) : ∀ M, model_wf M → ¬ p.True M := by
  intro M hM htrue
  unfold run at h
  split at h
  · next hrefuted =>
    have := (facts_hold hp hM htrue).1
    rw [show (facts p).isRefuted = true from hrefuted] at this
    cases this
  simp only [Traced.result_bind] at h
  generalize instances (plan (Context.of p) _) = result at h
  generalize result.2.context.problem.nodes.extract p.nodes.size = new at h
  split at h
  · cases h
  · cases h
  · cases h
  · next r _ =>
    simp only [Traced.result_bind] at h
    have : (if r.nodes.size != new.size || !r.facts.isEmpty then r.check p
        else if new.isEmpty then refutes (Context.of p) (build (if new.isEmpty then Context.of p
          else Context.of (p.extend new)) result.2.steps) #[] r.clauses r.proof
        else (p.extend new).wellFormed && refutes (Context.of (p.extend new)) (build (if new.isEmpty
          then Context.of p else Context.of (p.extend new)) result.2.steps) #[] r.clauses r.proof) = true := by
      by_contra hwrong
      rw [ite_eq_right hwrong] at h
      cases h
    split at this
    · exact r.check_sound hp this hM htrue
    · split at this
      · exact refutes_sound hp hM htrue this
      · rw [Bool.and_eq_true] at this
        exact refutes_sound this.1 hM (Cover.true_extend hp new htrue) this.2

/-- This engine only suggests models. -/
theorem run_ne_sat {p : Problem} {t : Context} {limit : Nat} {m : Model} :
    (run p t limit).result ≠ .sat m := by
  unfold run
  repeat' first | split | simp only [Traced.result_bind]
  all_goals simp

end Eremos.Circuit
