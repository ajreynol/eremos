import Eremos.Roots
import EremosProofs.Bridge
import EremosProofs.Constant
import EremosProofs.Cover.Axioms
import EremosProofs.Cover.Given
import EremosProofs.Quantifier
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue

/-!
# Roots of polynomials give models

`Certificate.check_sound`: a problem whose certificate is accepted has a model. It starts from the model
that Eremos found, and changes the value of one constant after the other. That a polynomial has a root
between two points where its signs differ is the intermediate value theorem.
-/

namespace Eremos

open Smtm SmtEval

namespace Roots

/-! ## Effects on terms -/

section

variable {p : Problem} (hp : p.wellFormed = true) {x : String}
include hp

theorem effects_node {i : Nat} (hi : i < p.nodes.size) {e : Effect}
    (h : (effects p x).getD i .none = e) :
    (p.nodes[i].op = .const x .real ∧ e = .smooth) ∨
    (e = .none ∧ p.nodes[i].op ≠ .const x .real ∧ p.nodes[i].op.binds = none ∧
      ∀ a ∈ p.nodes[i].args, (effects p x).getD a .none = .none) ∨
    (e = .smooth ∧ (p.nodes[i].op = .realAdd ∨ p.nodes[i].op = .realMul) ∧
      ∀ a ∈ p.nodes[i].args, (effects p x).getD a .none ≠ .any) ∨
    e = .any := by
  have hfold : (effects p x).getD i .none = effectOn x p.nodes[i].op
      (p.nodes[i].args.map fun a => (effects p x).getD a .none) := by
    refine (p.fold_getD (effectOn x) i hi).trans (congrArg _ (List.map_congr_left fun a ha => ?_))
    exact ite_eq_left (args_lt hp hi a ha)
  rw [hfold] at h
  unfold effectOn at h
  split at h
  · next hop => exact .inl ⟨hop, h.symm⟩
  · next hop =>
    split at h
    · exact .inr (.inr (.inr h.symm))
    · next hbinds =>
      split at h
      · next hargs =>
        refine .inr (.inl ⟨h.symm, hop, by simpa using hbinds, fun a ha => ?_⟩)
        exact eq_of_beq (List.all_eq_true.1 hargs _ (List.mem_map_of_mem ha))
      · split at h
        · next hargs =>
          refine .inr (.inr (.inl ⟨h.symm, hargs.1, fun a ha => ?_⟩))
          exact bne_iff_ne.1 (List.all_eq_true.1 hargs.2 _ (List.mem_map_of_mem ha))
        · exact .inr (.inr (.inr h.symm))

/-- A term on which the constant has no effect keeps its value. -/
theorem den_setReal {M : SmtModel} {r : ℝ} {i : Nat} (h : (effects p x).getD i .none = .none) :
    p.den (setReal M x r) i = p.den M i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < p.nodes.size
    · obtain ⟨_, h⟩ | ⟨_, hop, hbinds, hargs⟩ | ⟨h, _⟩ | h := effects_node hp hi h
      · cases h
      · rw [den_node hp hi, den_node hp hi]
        refine Op.eval_setReal hbinds hop (fun f s hf => ?_) fun t ht => ?_
        · obtain ⟨s', hs⟩ := Problem.exists_sortOf hp hi
          obtain ⟨_, ss, hsort, _⟩ := Problem.sortOf_node hs
          rw [hf] at hsort
          simp [Op.sort] at hsort
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
          exact ih a (args_lt hp hi a ha) (hargs a ha)
      · cases h
      · cases h
    · have hterm : p.term i = default := p.fold_getD_of_le Op.toSmt i (Nat.le_of_not_lt hi)
      simp only [Problem.den, hterm]
      rfl

/-- A term on which it has a smooth effect is a continuous function of it. -/
theorem den_smooth {M : SmtModel} (hM : model_wf M) {i : Nat} (h : (effects p x).getD i .none ≠ .any)
    (hreal : ∃ y, p.den M i = .Real y) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ r, p.den (setReal M x r) i = .Real (g r) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < p.nodes.size
    · obtain ⟨hop, _⟩ | ⟨hnone, _⟩ | ⟨_, hop, hargs⟩ | h' := effects_node hp hi rfl
      · refine ⟨id, continuous_id, fun r => ?_⟩
        rw [den_node hp hi, hop]
        obtain ⟨s', hs⟩ := Problem.exists_sortOf hp hi
        obtain ⟨_, ss, hsort, hforall⟩ := Problem.sortOf_node hs
        rw [hop] at hsort
        cases ss with
        | nil =>
          rw [List.forall₂_nil_right_iff.1 hforall]
          simp only [List.map_nil, Op.toSmt, __smtx_model_eval]
          exact setReal_lookup
        | cons => simp [Op.sort] at hsort
      · obtain ⟨y, hy⟩ := hreal
        exact ⟨fun _ => y, continuous_const, fun r => (den_setReal hp hnone).trans hy⟩
      · have spec := fun (N : SmtModel) (hN : model_wf N) => p.spec hp hN hi
        have key : ∀ (a b : Nat) (f : ℝ → ℝ → ℝ) (hf : Continuous fun z : ℝ × ℝ => f z.1 z.2),
            p.nodes[i].args = [a, b] → (∀ N, model_wf N → ∃ u v, p.den N a = .Real u ∧ p.den N b = .Real v ∧
              p.den N i = .Real (f u v)) →
            ∃ g : ℝ → ℝ, Continuous g ∧ ∀ r, p.den (setReal M x r) i = .Real (g r) := by
          intro a b f hf hab hden
          have ha : a ∈ p.nodes[i].args := by simp [hab]
          have hb : b ∈ p.nodes[i].args := by simp [hab]
          obtain ⟨u, v, hu, hv, _⟩ := hden M hM
          obtain ⟨g, hg, hga⟩ := ih a (args_lt hp hi a ha) (hargs a ha) ⟨u, hu⟩
          obtain ⟨k, hk, hkb⟩ := ih b (args_lt hp hi b hb) (hargs b hb) ⟨v, hv⟩
          refine ⟨fun r => f (g r) (k r), hf.comp (hg.prodMk hk), fun r => ?_⟩
          obtain ⟨u, v, hu, hv, h⟩ := hden _ (setReal_wf (x := x) (r := r) hM)
          rw [hga, SmtValue.Real.injEq] at hu
          rw [hkb, SmtValue.Real.injEq] at hv
          rw [h, ← hu, ← hv]
        rcases hop with hop | hop
        · have hargs' : ∃ a b, p.nodes[i].args = [a, b] := by
            obtain ⟨u, v, h, _⟩ := spec_realAdd (hop ▸ spec M hM)
            obtain ⟨a, l, h1, _, h2⟩ := List.map_eq_cons_iff.1 h
            obtain ⟨b, l', h3, _, h4⟩ := List.map_eq_cons_iff.1 h2
            exact ⟨a, b, by rw [h1, h3, List.map_eq_nil_iff.1 h4]⟩
          obtain ⟨a, b, hab⟩ := hargs'
          refine key a b (· + ·) (by fun_prop) hab fun N hN => ?_
          obtain ⟨u, v, h, hr⟩ := spec_realAdd (hop ▸ spec N hN)
          simp only [hab, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
          exact ⟨u, v, h.1, h.2, hr⟩
        · have hargs' : ∃ a b, p.nodes[i].args = [a, b] := by
            obtain ⟨u, v, h, _⟩ := spec_realMul (hop ▸ spec M hM)
            obtain ⟨a, l, h1, _, h2⟩ := List.map_eq_cons_iff.1 h
            obtain ⟨b, l', h3, _, h4⟩ := List.map_eq_cons_iff.1 h2
            exact ⟨a, b, by rw [h1, h3, List.map_eq_nil_iff.1 h4]⟩
          obtain ⟨a, b, hab⟩ := hargs'
          refine key a b (· * ·) (by fun_prop) hab fun N hN => ?_
          obtain ⟨u, v, h, hr⟩ := spec_realMul (hop ▸ spec N hN)
          simp only [hab, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
          exact ⟨u, v, h.1, h.2, hr⟩
      · exact absurd h' h
    · have hnone : (effects p x).getD i .none = .none := p.fold_getD_of_le _ i (Nat.le_of_not_lt hi)
      obtain ⟨y, hy⟩ := hreal
      exact ⟨fun _ => y, continuous_const, fun r => (den_setReal hp hnone).trans hy⟩

end

/-! ## Steps -/

/-- What a function that refutes problems owes. -/
def Refutes (refute : Problem → Bool) : Prop :=
  ∀ p : Problem, p.wellFormed = true → refute p = true → ∀ M, model_wf M → ¬ p.True M

section

variable {refute : Problem → Bool} (hrefute : Refutes refute) {q : Problem} (hq : q.wellFormed = true)

/-- These nodes are true. -/
def AllTrue (q : Problem) (M : SmtModel) (nodes : List Nat) : Prop :=
  ∀ i ∈ nodes, q.den M i = .Boolean true

include hrefute in
theorem claim_sound {nodes : List Nat} (h : claim refute q nodes = true) {M : SmtModel}
    (hM : model_wf M) : ¬ AllTrue q M nodes := by
  simp only [claim, Bool.and_eq_true] at h
  intro htrue
  exact hrefute _ h.1 h.2 M hM fun a ha => htrue a (by simpa using ha)

include hq

theorem den_real {M : SmtModel} (hM : model_wf M) {i : Nat} {a : Rat}
    (h : q.nodes[i]? = some ⟨.real a, []⟩) : q.den M i = .Real a := by
  have := spec_node hq hM h
  simp only [List.map_nil] at this
  generalize q.den M i = w at this
  cases this
  rfl

theorem den_le {M : SmtModel} (hM : model_wf M) {i a b : Nat} {u v : ℝ}
    (h : q.nodes[i]? = some ⟨.realLe, [a, b]⟩) (ha : q.den M a = .Real u) (hb : q.den M b = .Real v) :
    q.den M i = .Boolean (decide (u ≤ v)) := by
  obtain ⟨x, y, c, hargs, hr, hiff⟩ := spec_realLe (spec_node hq hM h)
  simp only [List.map_cons, List.map_nil, ha, hb, List.cons.injEq, SmtValue.Real.injEq, and_true] at hargs
  obtain ⟨rfl, rfl⟩ := hargs
  rw [hr]
  congr 1
  rw [Bool.eq_iff_iff, hiff, decide_eq_true_eq]

theorem den_not {M : SmtModel} (hM : model_wf M) {i a : Nat} {b : Bool}
    (h : q.nodes[i]? = some ⟨.not, [a]⟩) (ha : q.den M a = .Boolean b) : q.den M i = .Boolean !b := by
  obtain ⟨c, hargs, hr⟩ := Cover.spec_not (spec_node hq hM h)
  simp only [List.map_cons, List.map_nil, ha, List.cons.injEq, SmtValue.Boolean.injEq, and_true] at hargs
  rw [hr, hargs]

theorem den_eq_true {M : SmtModel} (hM : model_wf M) {i a b : Nat}
    (h : q.nodes[i]? = some ⟨.eq, [a, b]⟩) (hab : q.den M a = q.den M b) : q.den M i = .Boolean true := by
  obtain ⟨u, v, c, hargs, hr, hiff⟩ := spec_eq (spec_node hq hM h)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
  rw [hr, hiff.2 (by rw [← hargs.1, ← hargs.2, hab])]

include hrefute

/-- What is known stays true with a root as the value of the constant, and then more is known. -/
theorem step_sound {r : RootStep} {known : List Nat} (hfits : fits q r = true)
    (hknown : ∀ i ∈ known, (effects q r.name).getD i .none = .none)
    (hpoly : (effects q r.name).getD r.poly .none ≠ .any)
    (hlow : claim refute q (r.atLow :: (if r.rises then r.notMost else r.notLeast) :: known) = true)
    (hhigh : claim refute q (r.atHigh :: (if r.rises then r.notLeast else r.notMost) :: known) = true)
    {M : SmtModel} (hM : model_wf M) (htrue : AllTrue q M known) :
    ∃ N, model_wf N ∧ AllTrue q N (r.above :: r.below :: r.most :: r.least :: known) := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfits
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hle, hvar⟩, hzero⟩, hl⟩, hh⟩, hatLow⟩, hatHigh⟩, habove⟩, hbelow⟩, hmost⟩, hleast⟩,
    hnotMost⟩, hnotLeast⟩ := hfits
  have hwf : ∀ s, model_wf (setReal M r.name s) := fun s => setReal_wf hM
  -- The polynomial is a continuous function of the constant.
  obtain ⟨g, hg, hden⟩ := den_smooth hq hM hpoly (by
    obtain ⟨x, y, _, hargs, _⟩ := spec_realLe (spec_node hq hM hmost)
    simp only [List.map_cons, List.cons.injEq] at hargs
    exact ⟨x, hargs.1⟩)
  have hx : ∀ s, q.den (setReal M r.name s) r.var = .Real s := by
    intro s
    obtain ⟨hi, hnode⟩ := Array.getElem?_eq_some_iff.1 hvar
    rw [den_node hq hi, hnode]
    simp only [List.map_nil, Op.toSmt, __smtx_model_eval]
    exact setReal_lookup
  have hkeep : ∀ s, AllTrue q (setReal M r.name s) known := fun s i hi =>
    (den_setReal hq (hknown i hi)).trans (htrue i hi)
  have hM0 : ∀ s, q.den (setReal M r.name s) r.most = .Boolean (decide (g s ≤ 0)) := fun s => by
    have := den_le hq (hwf s) hmost (hden s) (den_real hq (hwf s) hzero)
    simpa using this
  have hL0 : ∀ s, q.den (setReal M r.name s) r.least = .Boolean (decide (0 ≤ g s)) := fun s => by
    have := den_le hq (hwf s) hleast (den_real hq (hwf s) hzero) (hden s)
    simpa using this
  -- Its signs at the ends.
  have hends : ∀ (s : Rat) (at_ end_ : Nat) (b : Bool), q.nodes[at_]? = some ⟨.eq, [r.var, end_]⟩ →
      q.nodes[end_]? = some ⟨.real s, []⟩ →
      claim refute q (at_ :: (if b then r.notMost else r.notLeast) :: known) = true →
      if b then g s ≤ 0 else 0 ≤ g s := by
    intro s at_ end_ b hat hend hclaim
    have hfalse := claim_sound hrefute hclaim (hwf s)
    have hat' := den_eq_true hq (hwf s) hat ((hx s).trans (den_real hq (hwf s) hend).symm)
    by_contra hneg
    refine hfalse fun i hi => ?_
    simp only [List.mem_cons] at hi
    rcases hi with rfl | rfl | hi
    · exact hat'
    · cases b
      · have : ¬ 0 ≤ g s := by simpa using hneg
        simpa [this] using den_not hq (hwf s) hnotLeast (hL0 s)
      · have : ¬ g s ≤ 0 := by simpa using hneg
        simpa [this] using den_not hq (hwf s) hnotMost (hM0 s)
    · exact hkeep s i hi
  have hle' : (r.lower : ℝ) ≤ r.upper := by exact_mod_cast hle
  -- So it has a root between them.
  obtain ⟨s, ⟨hs₁, hs₂⟩, hs⟩ : ∃ s ∈ Set.Icc (r.lower : ℝ) r.upper, g s = 0 := by
    cases hrises : r.rises
    · rw [hrises] at hlow hhigh
      have h1 := hends r.lower r.atLow r.low false hatLow hl hlow
      have h2 := hends r.upper r.atHigh r.high true hatHigh hh hhigh
      exact intermediate_value_Icc' hle' hg.continuousOn ⟨by simpa using h2, by simpa using h1⟩
    · rw [hrises] at hlow hhigh
      have h1 := hends r.lower r.atLow r.low true hatLow hl hlow
      have h2 := hends r.upper r.atHigh r.high false hatHigh hh hhigh
      exact intermediate_value_Icc hle' hg.continuousOn ⟨by simpa using h1, by simpa using h2⟩
  refine ⟨setReal M r.name s, hwf s, fun i hi => ?_⟩
  simp only [List.mem_cons] at hi
  rcases hi with rfl | rfl | rfl | rfl | hi
  · simpa [hs₁] using den_le hq (hwf s) habove (den_real hq (hwf s) hl) (hx s)
  · simpa [hs₂] using den_le hq (hwf s) hbelow (hx s) (den_real hq (hwf s) hh)
  · simp [hM0, hs]
  · simp [hL0, hs]
  · exact hkeep s i hi

/-- Some model makes everything known true, and not `wrong`. -/
theorem checkSteps_sound {wrong : Nat} : ∀ {steps : List RootStep} {known : List Nat},
    checkSteps refute q wrong steps known = true → ∀ {M : SmtModel}, model_wf M → AllTrue q M known →
    ∃ N, model_wf N ∧ q.den N wrong ≠ .Boolean true
  | [], known, h, M, hM, htrue => ⟨M, hM, fun hwrong => claim_sound hrefute h hM fun i hi => by
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hwrong
      · exact htrue i hi⟩
  | r :: steps, known, h, M, hM, htrue => by
    simp only [checkSteps, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hfits, hknown⟩, hpoly⟩, hlow⟩, hhigh⟩, hrest⟩ := h
    obtain ⟨N, hN, htrue⟩ := step_sound hrefute hq hfits hknown
      (by rcases hpoly with h | h <;> rw [h] <;> simp) hlow hhigh hM htrue
    exact checkSteps_sound hrest hN htrue

omit hrefute in
theorem isConjunction_sound {M : SmtModel} (hM : model_wf M) : ∀ {i : Nat} {l : List Nat},
    isConjunction q i l = true → q.den M i = .Boolean true → ∀ a ∈ l, q.den M a = .Boolean true
  | i, [a], h, hi => by
    simp only [isConjunction, beq_iff_eq] at h
    simpa [← h] using hi
  | i, a :: b :: rest, h, hi => by
    unfold isConjunction at h
    split at h
    · next c d hnode =>
      rw [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨x, y, hargs, hr⟩ := Cover.spec_and (spec_node hq hM hnode)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      rw [hi, SmtValue.Boolean.injEq, eq_comm, Bool.and_eq_true] at hr
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · rw [← h.1, hargs.1, hr.1]
      · exact isConjunction_sound hM h.2 (by rw [hargs.2, hr.2]) e he
    · cases h

end

/-- A problem with a certificate has a model. -/
theorem Certificate.check_sound {refute : Problem → Bool} (hrefute : Refutes refute) {c : Certificate}
    {p : Problem} (hp : p.wellFormed = true) {m : Model} (h : c.check refute p m = true) :
    ∃ M, model_wf M ∧ p.True M := by
  simp only [Certificate.check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hm, hq⟩, hknown⟩, hall⟩, hwrong⟩, hsteps⟩ := h
  obtain ⟨M, hM, hagree⟩ := exists_agree hm
  obtain ⟨N, hN, hnot⟩ := checkSteps_sound hrefute hq hsteps hM fun i hi =>
    den_of_valueOf hagree i _ (hknown i hi)
  refine ⟨N, hN, fun a ha => ?_⟩
  obtain ⟨hi, _⟩ := Problem.sortOf_node (Problem.sortOf_assert hp ha)
  rw [← Cover.den_extend p c.nodes N hi]
  refine isConjunction_sound hq hN hall ?_ a (Array.mem_toList_iff.2 ha)
  obtain ⟨b, hargs, _⟩ := Cover.spec_not (spec_node hq hN hwrong)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
  cases b
  · exact absurd (den_not hq hN hwrong hargs) (by simpa using hnot)
  · exact hargs

end Roots

end Eremos
