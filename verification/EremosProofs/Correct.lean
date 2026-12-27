import Eremos.Solve
import EremosProofs.Bridge
import EremosProofs.Circuit.Engine
import EremosProofs.Cover.Check
import EremosProofs.Rewrite
import EremosProofs.Roots
import EremosProofs.Traced

/-!
# The solver is correct

`solve_unsat` and `solve_sat` are the two theorems that Eremos exists to have:
its answers are true in the semantics of Logos.

They are about a `Problem`. That the problem is the one in the file is up to the
reader (`Eremos/Reader.lean`), which is tested and not proven. The program also gets events on the way to
an answer. `Traced.run_eq` says that the answer is still this one.
-/

namespace Eremos

open Smtm

/-- What an engine owes. These are about Logos's models and not about `Model`, which can only
describe values that a program can compute with. -/
structure Engine.Sound (e : Engine) : Prop where
  /-- When the engine answers `unsat`, no model of Logos makes the assertions true. -/
  unsat : ∀ (p : Problem) (limits : Limits), p.wellFormed = true → (e.run p limits).result = .unsat →
    ∀ M, model_wf M → ¬ p.True M
  /-- When it answers `sat`, some model of Logos does. -/
  sat : ∀ (p : Problem) (limits : Limits) (m : Model), p.wellFormed = true →
    (e.run p limits).result = .sat m → ∃ M, model_wf M ∧ p.True M

/-- The nodes that the search adds can be any at all: what follows from them is checked. -/
theorem Cover.conclude_unsat {p : Problem} (hp : p.wellFormed = true) {result : Verdict × Graph × Search}
    (h : (conclude p result).result = .unsat) : ∀ M, model_wf M → ¬ p.True M := by
  intro M hM
  unfold conclude at h
  split at h
  · simp only [Traced.result_bind, Traced.result_pure] at h
    split at h
    · next hc =>
      rw [Bool.and_eq_true] at hc
      exact fun htrue => check_sound hc.1 hM (by simp) hc.2 (true_extend hp _ htrue)
    · simp at h
  · simp at h
  · simp only [Traced.result_bind, Traced.result_pure] at h
    split at h <;> simp at h
  · simp at h
  · simp at h

theorem Cover.conclude_sat {p : Problem} (hp : p.wellFormed = true) {result : Verdict × Graph × Search}
    {m : Model} (h : (conclude p result).result = .sat m) : ∃ M, model_wf M ∧ p.True M := by
  unfold conclude at h
  split at h
  · simp only [Traced.result_bind, Traced.result_pure] at h
    split at h <;> simp at h
  · simp at h
  · simp only [Traced.result_bind, Traced.result_pure] at h
    split at h
    · next hc => exact Certificate.check_sound hp hc
    · simp at h
  · simp at h
  · simp at h

theorem Cover.attempt_unsat {p : Problem} (hp : p.wellFormed = true) {rich : Bool} {limit : Nat}
    {completes seeksModels : Bool} (h : (attempt p rich limit completes seeksModels).result = .unsat) :
    ∀ M, model_wf M → ¬ p.True M := by
  unfold attempt at h
  split at h
  · simp at h
  · simp only [Traced.result_bind] at h
    exact conclude_unsat hp h

theorem Cover.attempt_sat {p : Problem} (hp : p.wellFormed = true) {rich : Bool} {limit : Nat}
    {completes seeksModels : Bool} {m : Model}
    (h : (attempt p rich limit completes seeksModels).result = .sat m) : ∃ M, model_wf M ∧ p.True M := by
  unfold attempt at h
  split at h
  · simp at h
  · simp only [Traced.result_bind] at h
    exact conclude_sat hp h

theorem Cover.refute_sound : Roots.Refutes refute := by
  intro p hp h
  unfold refute at h
  split at h
  · exact attempt_unsat hp (by assumption)
  · cases h

theorem Cover.attemptRoots_unsat {p : Problem} (hp : p.wellFormed = true) {limit more : Nat}
    (h : (attemptRoots p limit more).result = .unsat) : ∀ M, model_wf M → ¬ p.True M := by
  induction more with
  | zero => exact attempt_unsat hp h
  | succ more ih =>
    unfold attemptRoots at h
    split at h
    · simp at h
    · simp only [Traced.result_bind] at h
      split at h
      · exact conclude_unsat hp h
      · simp only [Traced.result_bind] at h
        split at h
        · simp at h
        · exact ih h

theorem Cover.attemptRoots_sat {p : Problem} (hp : p.wellFormed = true) {limit more : Nat} {m : Model}
    (h : (attemptRoots p limit more).result = .sat m) : ∃ M, model_wf M ∧ p.True M := by
  induction more with
  | zero => exact attempt_sat hp h
  | succ more ih =>
    unfold attemptRoots at h
    split at h
    · simp at h
    · simp only [Traced.result_bind] at h
      split at h
      · exact conclude_sat hp h
      · simp only [Traced.result_bind] at h
        split at h
        · next hright =>
          obtain ⟨point, _, h⟩ := List.exists_of_findSome?_eq_some hright
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨⟨c, m⟩, _, h⟩ := h
          split at h
          · next hc => exact Roots.Certificate.check_sound refute_sound hp hc
          · cases h
        · exact ih h

/-! A strategy only says which instances to look at, so nothing has to be known about it. -/

theorem Cover.attemptWith_unsat {p : Problem} (hp : p.wellFormed = true) {strategy : Game.Strategy}
    {limit : Nat} (h : (attemptWith strategy p limit).result = .unsat) :
    ∀ M, model_wf M → ¬ p.True M := by
  unfold attemptWith at h
  simp only [Traced.result_bind] at h
  split at h
  · simp only [Traced.result_bind] at h
    split at h
    · simp only [Traced.result_bind, Traced.result_pure] at h
      split at h <;> cases h
    · cases h
  · simp only [Traced.result_bind] at h
    exact conclude_unsat hp h

theorem Cover.attemptWith_sat {p : Problem} (hp : p.wellFormed = true) {strategy : Game.Strategy}
    {limit : Nat} {m : Model} (h : (attemptWith strategy p limit).result = .sat m) :
    ∃ M, model_wf M ∧ p.True M := by
  unfold attemptWith at h
  simp only [Traced.result_bind] at h
  split at h
  · simp only [Traced.result_bind] at h
    split at h
    · simp only [Traced.result_bind, Traced.result_pure] at h
      split at h
      · next hc =>
        cases h
        exact Certificate.check_sound hp hc
      · cases h
    · cases h
  · simp only [Traced.result_bind] at h
    exact conclude_sat hp h

theorem Cover.attemptBoth_unsat {p : Problem} (hp : p.wellFormed = true) {strategy : Game.Strategy}
    {limit share more : Nat} (h : (attemptBoth strategy p limit share more).result = .unsat) :
    ∀ M, model_wf M → ¬ p.True M := by
  induction more generalizing share with
  | zero => exact attempt_unsat hp h
  | succ more ih =>
    unfold attemptBoth at h
    simp only [Traced.result_bind] at h
    split at h
    · split at h
      · exact attempt_unsat hp h
      · simp only [Traced.result_bind] at h
        split at h
        · exact ih h
        · exact attempt_unsat hp h
    · exact attemptWith_unsat hp h

theorem Cover.attemptBoth_sat {p : Problem} (hp : p.wellFormed = true) {strategy : Game.Strategy}
    {limit share more : Nat} {m : Model} (h : (attemptBoth strategy p limit share more).result = .sat m) :
    ∃ M, model_wf M ∧ p.True M := by
  induction more generalizing share with
  | zero => exact attempt_sat hp h
  | succ more ih =>
    unfold attemptBoth at h
    simp only [Traced.result_bind] at h
    split at h
    · split at h
      · exact attempt_sat hp h
      · simp only [Traced.result_bind] at h
        split at h
        · exact ih h
        · exact attempt_sat hp h
    · exact attemptWith_sat hp h

theorem Cover.attemptMatch_unsat {p : Problem} (hp : p.wellFormed = true) {game : Game.Match}
    {limit share more : Nat} (h : (attemptMatch game p limit share more).result = .unsat) :
    ∀ M, model_wf M → ¬ p.True M := by
  induction more generalizing game share with
  | zero => exact attempt_unsat hp h
  | succ more ih =>
    unfold attemptMatch at h
    simp only [Traced.result_bind] at h
    split at h
    · exact attemptBoth_unsat hp h
    · split at h
      · exact attempt_unsat hp h
      · simp only [Traced.result_bind] at h
        split at h
        · exact ih h
        · exact attempt_unsat hp h

theorem Cover.attemptMatch_sat {p : Problem} (hp : p.wellFormed = true) {game : Game.Match}
    {limit share more : Nat} {m : Model} (h : (attemptMatch game p limit share more).result = .sat m) :
    ∃ M, model_wf M ∧ p.True M := by
  induction more generalizing game share with
  | zero => exact attempt_sat hp h
  | succ more ih =>
    unfold attemptMatch at h
    simp only [Traced.result_bind] at h
    split at h
    · exact attemptBoth_sat hp h
    · split at h
      · exact attempt_sat hp h
      · simp only [Traced.result_bind] at h
        split at h
        · exact ih h
        · exact attempt_sat hp h

theorem Cover.engine_sound : Cover.engine.Sound where
  unsat p limits hp h := by
    unfold Cover.engine at h
    dsimp only at h
    repeat' first | split at h | simp only [Traced.result_bind] at h
    all_goals
      first
      | exact attempt_unsat hp h
      | exact attemptRoots_unsat hp h
      | exact attemptMatch_unsat hp h
  sat p limits m hp h := by
    unfold Cover.engine at h
    dsimp only at h
    repeat' first | split at h | simp only [Traced.result_bind] at h
    all_goals
      first
      | exact attempt_sat hp h
      | exact attemptRoots_sat hp h
      | exact attemptMatch_sat hp h

/-- This engine only suggests models. -/
theorem Repair.engine_sound : Repair.engine.Sound := by
  have never : ∀ p limits, (Repair.engine.run p limits).result ≠ .unsat ∧
      ∀ m, (Repair.engine.run p limits).result ≠ .sat m := by
    intro p limits
    unfold Repair.engine
    dsimp only
    repeat' first | split | simp only [Traced.result_bind]
    all_goals simp
  exact ⟨fun p limits _ h => absurd h (never p limits).1,
    fun p limits m _ h => absurd h ((never p limits).2 m)⟩

theorem Circuit.engine_sound : Circuit.engine.Sound where
  unsat p limits hp h := by
    unfold Circuit.engine at h
    dsimp only at h
    repeat' split at h
    all_goals first | exact run_unsat hp h | cases h
  sat p limits m _ h := by
    unfold Circuit.engine at h
    dsimp only at h
    repeat' split at h
    all_goals first | exact absurd h run_ne_sat | cases h

/-- Every engine is sound. This is where a new engine's proof goes. -/
theorem engines_sound : ∀ e ∈ engines, e.Sound := by
  simp only [engines, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨Repair.engine_sound, Cover.engine_sound, Circuit.engine_sound⟩

theorem Claim.settle_unsat {p : Problem} {c : Claim} (h : c.settle p = .unsat) : c = .unsat := by
  unfold settle at h
  split at h
  · rfl
  · simp at h
  · split at h <;> simp at h
  · simp at h
  · simp at h

theorem Claim.settle_sat {p : Problem} {c : Claim} {m : Model} (h : c.settle p = .sat m) :
    c = .sat m ∨ p.holds m = true := by
  unfold settle at h
  split at h
  · simp at h
  · exact .inl (by simpa using h)
  · split at h
    · next hm => exact .inr (by simp at h; exact h ▸ hm)
    · simp at h
  · simp at h
  · simp at h

theorem runEngines_unsat {p : Problem} (hp : p.wellFormed = true) {limits : Limits} {round : Option Nat}
    {es : List Engine} (hes : ∀ e ∈ es, e.Sound) {reasons hopeless : List String}
    (h : (runEngines p limits round es reasons hopeless).result.1 = .unsat) :
    ∀ M, model_wf M → ¬ p.True M := by
  induction es generalizing reasons hopeless with
  | nil => simp [runEngines] at h
  | cons e es ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hes
    unfold runEngines at h
    simp only [Traced.result_bind] at h
    split at h
    · exact ih hes.2 h
    · exact hes.1.unsat p _ hp (Claim.settle_unsat h)

theorem runEngines_sat {p : Problem} (hp : p.wellFormed = true) {limits : Limits} {round : Option Nat}
    {es : List Engine} (hes : ∀ e ∈ es, e.Sound) {reasons hopeless : List String} {m : Model}
    (h : (runEngines p limits round es reasons hopeless).result.1 = .sat m) :
    ∃ M, model_wf M ∧ p.True M := by
  induction es generalizing reasons hopeless with
  | nil => simp [runEngines] at h
  | cons e es ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hes
    unfold runEngines at h
    simp only [Traced.result_bind] at h
    split at h
    · exact ih hes.2 h
    · exact (Claim.settle_sat h).elim (hes.1.sat p _ m hp) exists_true_of_holds

theorem runRounds_unsat {p : Problem} (hp : p.wellFormed = true) {limits : Limits}
    {es : List Engine} (hes : ∀ e ∈ es, e.Sound) {round more : Nat}
    (h : (runRounds p limits es round more).result = .unsat) : ∀ M, model_wf M → ¬ p.True M := by
  induction more generalizing es round with
  | zero =>
    unfold runRounds at h
    simp only [Traced.result_bind, Traced.result_pure] at h
    exact runEngines_unsat hp hes h
  | succ more ih =>
    unfold runRounds at h
    simp only [Traced.result_bind] at h
    split at h
    · split at h
      · simp at h
      · next e he =>
        simp only [Traced.result_bind, Traced.result_pure] at h
        refine runEngines_unsat hp (fun e' he' => hes e' ?_) h
        exact (List.mem_filter.1 (he ▸ he')).1
      · exact ih (fun e he => hes e (List.mem_filter.1 he).1) h
    · next heq => exact runEngines_unsat hp hes ((congrArg Prod.fst heq).trans h)

theorem runRounds_sat {p : Problem} (hp : p.wellFormed = true) {limits : Limits}
    {es : List Engine} (hes : ∀ e ∈ es, e.Sound) {round more : Nat} {m : Model}
    (h : (runRounds p limits es round more).result = .sat m) : ∃ M, model_wf M ∧ p.True M := by
  induction more generalizing es round with
  | zero =>
    unfold runRounds at h
    simp only [Traced.result_bind, Traced.result_pure] at h
    exact runEngines_sat hp hes h
  | succ more ih =>
    unfold runRounds at h
    simp only [Traced.result_bind] at h
    split at h
    · split at h
      · simp at h
      · next e he =>
        simp only [Traced.result_bind, Traced.result_pure] at h
        refine runEngines_sat hp (fun e' he' => hes e' ?_) h
        exact (List.mem_filter.1 (he ▸ he')).1
      · exact ih (fun e he => hes e (List.mem_filter.1 he).1) h
    · next heq => exact runEngines_sat hp hes ((congrArg Prod.fst heq).trans h)

theorem Problem.prepared_sound {p : Problem} (hp : p.wellFormed = true) :
    p.prepared.wellFormed = true ∧ ∀ M, model_wf M → (p.prepared.True M ↔ p.True M) := by
  unfold prepared
  dsimp only
  generalize hq : (if p.recognize.wellFormed = true then p.recognize else p) = q
  have hwf : q.wellFormed = true ∧ ∀ M, model_wf M → (q.True M ↔ p.True M) := by
    subst hq
    split
    · next hq => exact ⟨hq, fun M hM => true_recognize hp hq hM⟩
    · exact ⟨hp, fun M _ => Iff.rfl⟩
  split
  · next h =>
    rw [Bool.and_eq_true] at h
    exact ⟨h.2, fun M hM => (true_restrict hwf.1 h.2 h.1).trans (hwf.2 M hM)⟩
  · exact hwf

/-- If the solver answers `unsat`, the problem is unsatisfiable. -/
theorem solve_unsat {p : Problem} {limits : Limits} (h : solve p limits = .unsat) :
    smt_satisfiability p.toSmt false := by
  unfold solve solveTraced at h
  split at h
  · next hp =>
    simp only [Traced.result_bind] at h
    refine unsat_of_den hp fun M hM => ((Problem.prepared_sound hp).2 M hM).not.1 ?_
    split at h <;> exact runRounds_unsat (Problem.prepared_sound hp).1
      (fun e he => engines_sound e (List.mem_filter.1 he).1) h M hM
  · simp at h

/-- If the solver answers `sat`, the problem is satisfiable. -/
theorem solve_sat {p : Problem} {limits : Limits} {m : Model} (h : solve p limits = .sat m) :
    smt_satisfiability p.toSmt true := by
  unfold solve solveTraced at h
  split at h
  · next hp =>
    simp only [Traced.result_bind] at h
    have : ∃ M, model_wf M ∧ p.prepared.True M := by
      split at h <;> exact runRounds_sat (Problem.prepared_sound hp).1
        (fun e he => engines_sound e (List.mem_filter.1 he).1) h
    obtain ⟨M, hM, htrue⟩ := this
    exact sat_of_true hp ⟨M, hM, ((Problem.prepared_sound hp).2 M hM).1 htrue⟩
  · simp at h

end Eremos
