import Eremos.Solve
import EremosProofs.Bridge
import EremosProofs.Cells

/-!
# The solver is correct

`solve_unsat` and `solve_sat` are the two theorems that Eremos exists to have:
its answers are true in the semantics of Logos.

They are about a `Problem`. That the problem is the one in the file is up to the
reader (`Eremos/Reader.lean`), which is tested and not proven.
-/

namespace Eremos

open Smtm

/-- When the engine answers `unsat`, no assignment satisfies the problem. -/
def Engine.Sound (e : Engine) : Prop :=
  ∀ (p : Problem) (limits : Limits), p.wellFormed = true → e.run p limits = .unsat →
    ∀ ρ, p.holds ρ = false

/-- Every engine is sound. This is where a new engine's proof goes. -/
theorem engines_sound : ∀ e ∈ engines, e.Sound := by
  simp only [engines, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact fun p limits hp h => Cells.engine_sound hp limits h

theorem runEngines_unsat {p : Problem} (hp : p.wellFormed = true) {limits : Limits}
    {es : List Engine} (hes : ∀ e ∈ es, e.Sound) {reasons : List String}
    (h : runEngines p limits es reasons = .unsat) : ∀ ρ, p.holds ρ = false := by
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
    {m : Model} (h : runEngines p limits es reasons = .sat m) : p.holds m.assignment = true := by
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

/-- If the solver answers `unsat`, the problem is unsatisfiable. -/
theorem solve_unsat {p : Problem} {limits : Limits} (h : solve p limits = .unsat) :
    smt_satisfiability p.toSmt false := by
  unfold solve at h
  split at h
  · next hp => exact unsat_of_not_holds hp (runEngines_unsat hp engines_sound h)
  · simp at h

/-- If the solver answers `sat`, the problem is satisfiable. -/
theorem solve_sat {p : Problem} {limits : Limits} {m : Model} (h : solve p limits = .sat m) :
    smt_satisfiability p.toSmt true := by
  unfold solve at h
  split at h
  · next hp => exact sat_of_holds hp (runEngines_sat h)
  · simp at h

end Eremos
