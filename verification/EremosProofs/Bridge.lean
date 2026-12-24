import Cpc.Proofs.ModelEval
import EremosProofs.Model
import EremosProofs.Semantics

/-!
# From facts about terms to answers

* `unsat_of_den`: a problem is unsatisfiable if no model of Logos makes all of its
  assertions true. Engines prove this.
* `sat_of_holds`: a problem is satisfiable if its assertions evaluate to `true` in a
  model that Eremos found. This is proven here for every engine.
-/

namespace Eremos

open Smtm SmtEval

/-- The assertions are true in `M`. -/
def Problem.True (p : Problem) (M : SmtModel) : Prop :=
  ∀ a ∈ p.asserts, p.den M a = .Boolean true

/-- The conjunction of the assertions is true or false, and says whether all are
true. -/
theorem eval_toSmt {p : Problem} (hp : p.wellFormed = true) {M : SmtModel} (hM : model_wf M) :
    ∃ b, __smtx_model_eval M p.toSmt = .Boolean b ∧ (b = true ↔ p.True M) := by
  have hassert : ∀ a ∈ p.asserts.toList, ∃ b, __smtx_model_eval M (p.term a) = .Boolean b :=
    fun a ha => eq_boolean_of_typeof
      (p.typeof_den hM (p.sortOf_assert hp (Array.mem_toList_iff.1 ha)))
  simp only [Problem.True, ← Array.mem_toList_iff, Problem.toSmt, Problem.den]
  generalize p.asserts.toList = l at hassert
  induction l with
  | nil => exact ⟨true, by simp [__smtx_model_eval]⟩
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hassert
    obtain ⟨x, hx⟩ := hassert.1
    obtain ⟨y, hy, hiff⟩ := ih hassert.2
    refine ⟨x && y, ?_, ?_⟩
    · simp [__smtx_model_eval, hx, hy, __smtx_model_eval_and, SmtEval.native_and]
    · simp [hx, hiff]

/-- A problem is unsatisfiable in Logos if no model makes its assertions true. -/
theorem unsat_of_den {p : Problem} (hp : p.wellFormed = true)
    (h : ∀ M, model_wf M → ¬ p.True M) : smt_satisfiability p.toSmt false := by
  refine .intro_false _ fun M hM => ?_
  obtain ⟨b, hb, hiff⟩ := eval_toSmt hp hM
  cases b
  · exact hb
  · exact absurd (hiff.1 rfl) (h M hM)

/-! ## Evaluation -/

theorem Val.toSmt_inj {u v : Val} : u.toSmt = v.toSmt ↔ u = v := by
  cases u <;> cases v <;> simp [toSmt]
  next w x v y =>
    rintro rfl
    exact ⟨fun h => heq_of_eq (BitVec.eq_of_toNat_eq h), fun h => congrArg _ (eq_of_heq h)⟩

theorem Val.eval_eq (u v : Val) :
    __smtx_model_eval_eq u.toSmt v.toSmt = .Boolean (decide (u = v)) := by
  unfold __smtx_model_eval_eq
  split
  · next h _ => cases u <;> simp [toSmt] at h
  · simp only [native_veq, toSmt_inj]

/-- Where the evaluator gives a value, Logos gives the same one. -/
theorem Op.eval_sound {M : SmtModel} {m : Model} (hm : Agree M m) {op : Op} {vs : List Val}
    {v : Val} (h : op.eval m vs = some v) {ts : List SmtTerm}
    (hts : List.Forall₂ (fun t u => __smtx_model_eval M t = Val.toSmt u) ts vs) :
    __smtx_model_eval M (op.toSmt ts) = v.toSmt := by
  unfold Op.eval at h
  split at h
  · cases hts
    simpa [Op.toSmt, __smtx_model_eval] using hm _ _ _ h
  · cases hts; cases h; simp [Op.toSmt, __smtx_model_eval, Val.toSmt]
  · cases hts; cases h; simp [Op.toSmt, __smtx_model_eval, Val.toSmt]
  · obtain _ | ⟨ha, _ | _⟩ := hts
    cases h
    simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, __smtx_model_eval_not, native_not]
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    cases h
    simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_and,
      SmtEval.native_and]
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    cases h
    simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_or,
      SmtEval.native_or]
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    cases h
    simp only [Op.toSmt, __smtx_model_eval, ha, hb]
    exact Val.eval_eq _ _
  · cases h
    have hmap : ts.map (__smtx_model_eval M) = vs.map Val.toSmt := by
      induction hts with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, h, ih]
    obtain ⟨b, hb, hiff⟩ := distinctValue_eq (us := vs.map Val.toSmt) (List.pairwise_map.2
      (List.pairwise_of_forall fun u v => ⟨_, Val.eval_eq u v, by simp [Val.toSmt_inj]⟩))
    rw [Op.toSmt, eval_distinct, hmap, hb, Val.toSmt, SmtValue.Boolean.injEq, Bool.eq_iff_iff,
      hiff, List.pairwise_map]
    simp only [ne_eq, Val.toSmt_inj, decide_eq_true_eq]
  · next c u w =>
    obtain _ | ⟨hc, _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩⟩ := hts
    cases h
    simp only [Op.toSmt, __smtx_model_eval, ha, hb, hc]
    cases c <;> simp [Val.toSmt, __smtx_model_eval_ite]
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    cases h
    simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_plus, native_zplus]
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    cases h
    simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_mult, native_zmult]
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    cases h
    simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_leq, native_zleq]
  · obtain _ | ⟨ha, _ | _⟩ := hts
    split at h
    · simp at h
    · next hk =>
      cases h
      simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, __smtx_model_eval_eq, native_veq, hk,
        __smtx_model_eval_ite, __smtx_model_eval_div_total, native_div_total]
  · obtain _ | ⟨ha, _ | _⟩ := hts
    split at h
    · simp at h
    · next hk =>
      cases h
      simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, __smtx_model_eval_eq, native_veq, hk,
        __smtx_model_eval_ite, __smtx_model_eval_mod_total, native_mod_total]
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    split at h
    · simp at h
    · next hk =>
      cases h
      simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_eq, native_veq, hk,
        __smtx_model_eval_ite, __smtx_model_eval_div_total, native_div_total]
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    split at h
    · simp at h
    · next hk =>
      cases h
      simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_eq, native_veq, hk,
        __smtx_model_eval_ite, __smtx_model_eval_mod_total, native_mod_total]
  · cases hts
    split at h
    · next hn => cases h; simp [Op.toSmt, __smtx_model_eval, Val.toSmt, Nat.mod_eq_of_lt hn]
    · simp at h
  · next w u x =>
    obtain _ | ⟨ha, _ | _⟩ := hts
    split at h
    · next hu =>
      subst hu; cases h
      simpa only [Op.toSmt, Val.toSmt, BitVec.toNat_ofNat] using WordUnary.eval_toSmt _ x.isLt ha
    · simp at h
  · next w u x v y =>
    obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    split at h
    · next hu =>
      obtain ⟨rfl, rfl⟩ := hu; cases h
      simpa only [Op.toSmt, Val.toSmt, BitVec.toNat_ofNat] using WordBinary.eval_toSmt _ x.isLt y.isLt ha hb
    · simp at h
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    cases h
    simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_bvult,
      __smtx_model_eval_bvugt, native_zlt]
  · next w u x v y =>
    obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    split at h
    · next hu =>
      subst hu; cases h
      simpa only [Op.toSmt, Val.toSmt, BitVec.toNat_ofNat] using eval_concat ha hb
    · simp at h
  · obtain _ | ⟨ha, _ | _⟩ := hts
    split at h
    · next hl =>
      cases h
      simpa only [Op.toSmt, Val.toSmt, BitVec.toNat_ofNat] using eval_extract hl ha
    · simp at h
  · next k w x =>
    obtain _ | ⟨ha, _ | _⟩ := hts
    cases h
    simpa only [Op.toSmt, Val.toSmt, BitVec.toNat_ofNat] using eval_zeroExtend x.isLt ha
  · next w k v x =>
    obtain _ | ⟨ha, _ | _⟩ := hts
    split at h
    · next hv =>
      subst hv; cases h
      simpa only [Op.toSmt, Val.toSmt, BitVec.toNat_ofNat] using eval_signExtend x.isLt ha
    · simp at h
  · obtain _ | ⟨ha, _ | _⟩ := hts
    cases h
    simpa only [Op.toSmt, Val.toSmt] using eval_wordToInt ha
  · obtain _ | ⟨ha, _ | _⟩ := hts
    cases h
    simpa only [Op.toSmt, Val.toSmt, BitVec.toNat_ofInt] using eval_intToWord ha
  · simp at h

theorem den_of_valueOf {p : Problem} {M : SmtModel} {m : Model} (hm : Agree M m) (i : Nat)
    (v : Val) (h : p.valueOf m i = some v) : p.den M i = v.toSmt := by
  induction i using Nat.strongRecOn generalizing v with
  | ind i ih =>
    obtain ⟨hi, vs, hv, hargs⟩ := p.valueOf_node h
    have hlt : ∀ a ∈ p.nodes[i].args, a < i := by
      intro a ha
      obtain ⟨_, _, h⟩ := Problem.exists_of_mem hargs a ha
      exact h.1
    rw [Problem.den, p.term_node hi hlt]
    refine Op.eval_sound hm hv (List.forall₂_map_left_iff.2 ?_)
    exact hargs.imp fun a u h => ih a h.1 u h.2

/-- A problem is satisfiable in Logos if its assertions evaluate to `true`. -/
theorem sat_of_holds {p : Problem} (hp : p.wellFormed = true) {m : Model} (h : p.holds m = true) :
    smt_satisfiability p.toSmt true := by
  obtain ⟨M, hM, hm⟩ := exists_agree m
  obtain ⟨b, hb, hiff⟩ := eval_toSmt hp hM
  refine .intro_true _ ⟨M, hM, ?_⟩
  rw [hb, hiff.2 fun a ha => den_of_valueOf hm a _ (p.holds_iff.1 h a ha)]

end Eremos
