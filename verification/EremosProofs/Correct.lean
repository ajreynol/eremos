import Eremos.Solve
import EremosProofs.Bridge
import EremosProofs.Cover.Check

/-!
# The solver is correct

`solve_unsat` and `solve_sat` are the two theorems that Eremos exists to have:
its answers are true in the semantics of Logos.

They are about a `Problem`. That the problem is the one in the file is up to the
reader (`Eremos/Reader.lean`), which is tested and not proven.
-/

namespace Eremos

open Smtm

/-- When the engine answers `unsat`, no model of Logos makes the assertions true.

This is about Logos's models and not about `Model`, which can only describe values
that a program can compute with. -/
def Engine.Sound (e : Engine) : Prop :=
  ∀ (p : Problem) (limits : Limits), p.wellFormed = true → e.run p limits = .unsat →
    ∀ M, model_wf M → ¬ p.True M

/-- The nodes that the search adds can be any at all: what follows from them is checked. -/
theorem Cover.attempt_unsat {p : Problem} (hp : p.wellFormed = true) {rich : Bool} {limit : Nat}
    (h : attempt p rich limit = .unsat) : ∀ M, model_wf M → ¬ p.True M := by
  intro M hM
  unfold attempt at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · split at h
      · next hc =>
        rw [Bool.and_eq_true] at hc
        exact fun htrue => check_sound hc.1 hM hc.2 (true_extend hp _ htrue)
      · simp at h
    · next hs => exact absurd h hs

theorem Cover.engine_sound : Cover.engine.Sound := by
  intro p limits hp h
  unfold Cover.engine at h
  dsimp only at h
  split at h
  · exact attempt_unsat hp h
  · split at h <;> exact attempt_unsat hp h

/-- This engine never answers `unsat`. -/
theorem Repair.engine_sound : Repair.engine.Sound := by
  intro p limits _ h
  unfold Repair.engine at h
  dsimp only at h
  repeat' split at h
  all_goals simp at h

/-- Every engine is sound. This is where a new engine's proof goes. -/
theorem engines_sound : ∀ e ∈ engines, e.Sound := by
  simp only [engines, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨Repair.engine_sound, Cover.engine_sound⟩

theorem runEngines_unsat {p : Problem} (hp : p.wellFormed = true) {limits : Limits}
    {es : List Engine} (hes : ∀ e ∈ es, e.Sound) {reasons : List String}
    (h : runEngines p limits es reasons = .unsat) : ∀ M, model_wf M → ¬ p.True M := by
  induction es generalizing reasons with
  | nil => simp [runEngines] at h
  | cons e es ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hes
    unfold runEngines at h
    split at h
    · next he => exact hes.1 p limits hp he
    · split at h
      · simp at h
      · exact ih hes.2 h
    · exact ih hes.2 h

theorem runEngines_sat {p : Problem} {limits : Limits} {es : List Engine} {reasons : List String}
    {m : Model} (h : runEngines p limits es reasons = .sat m) : p.holds m = true := by
  induction es generalizing reasons with
  | nil => simp [runEngines] at h
  | cons e es ih =>
    unfold runEngines at h
    split at h
    · simp at h
    · split at h
      · next hm => simp only [Result.sat.injEq] at h; exact h ▸ hm
      · exact ih h
    · exact ih h

theorem runRounds_unsat {p : Problem} (hp : p.wellFormed = true) {limits : Limits}
    {es : List Engine} (hes : ∀ e ∈ es, e.Sound) {round more : Nat}
    (h : runRounds p limits es round more = .unsat) : ∀ M, model_wf M → ¬ p.True M := by
  induction more generalizing es round with
  | zero => exact runEngines_unsat hp hes h
  | succ more ih =>
    unfold runRounds at h
    split at h
    · split at h
      · simp at h
      · next e he =>
        refine runEngines_unsat hp (fun e' he' => hes e' ?_) h
        exact (List.mem_filter.1 (he ▸ he')).1
      · exact ih (fun e he => hes e (List.mem_filter.1 he).1) h
    · refine runEngines_unsat hp (fun e he => ?_) h
      obtain ⟨e, hmem, rfl⟩ := List.mem_map.1 he
      exact fun p limits hp h => hes e hmem p _ hp h

theorem runRounds_sat {p : Problem} {limits : Limits} {es : List Engine} {round more : Nat}
    {m : Model} (h : runRounds p limits es round more = .sat m) : p.holds m = true := by
  induction more generalizing es round with
  | zero => exact runEngines_sat h
  | succ more ih =>
    unfold runRounds at h
    split at h
    · split at h
      · simp at h
      · exact runEngines_sat h
      · exact ih h
    · exact runEngines_sat h

/-- If the solver answers `unsat`, the problem is unsatisfiable. -/
theorem solve_unsat {p : Problem} {limits : Limits} (h : solve p limits = .unsat) :
    smt_satisfiability p.toSmt false := by
  unfold solve at h
  dsimp only at h
  split at h
  · next hp =>
    split at h <;> exact unsat_of_den hp
      (runRounds_unsat hp (fun e he => engines_sound e (List.mem_filter.1 he).1) h)
  · simp at h

/-- If the solver answers `sat`, the problem is satisfiable. -/
theorem solve_sat {p : Problem} {limits : Limits} {m : Model} (h : solve p limits = .sat m) :
    smt_satisfiability p.toSmt true := by
  unfold solve at h
  dsimp only at h
  split at h
  · next hp => split at h <;> exact sat_of_holds hp (runRounds_sat h)
  · simp at h

end Eremos
