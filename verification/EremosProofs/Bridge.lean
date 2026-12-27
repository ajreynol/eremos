import Cpc.Proofs.ModelEval
import EremosProofs.Model
import EremosProofs.Semantics

/-!
# From facts about terms to answers

* `unsat_of_den`: a problem is unsatisfiable if no model of Logos makes all of its
  assertions true. Engines prove this.
* `exists_true_of_holds`: some model makes the assertions true if they evaluate to `true` in a
  model that Eremos found. This is proven here for every engine.
* `sat_of_true`: then the problem is satisfiable.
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

theorem Val.IsPlain.toSmt_eq {v : Val} {s : Srt} (h : v.IsPlain s) : v.toSmt = v.plain := by
  cases h <;> simp only [toSmt, plain, textValue]

theorem Val.toSmt_iff {u v : Val} : u.toSmt = v.toSmt ↔ u = v :=
  ⟨Val.toSmt_inj, congrArg _⟩

theorem Val.eval_eq (u v : Val) :
    __smtx_model_eval_eq u.toSmt v.toSmt = .Boolean (decide (u = v)) := by
  unfold __smtx_model_eval_eq
  split
  · next h _ => exact absurd h (u.toSmt_ne_regLan _)
  · simp only [native_veq, toSmt_iff]

/-- Applying a symbol to terms gives what it says for their values. -/
theorem eval_foldl_apply {M : SmtModel} : ∀ {ts : List SmtTerm} {f : SmtTerm},
    (∀ s d i j, f ≠ .DtSel s d i j) → (∀ s d i, f ≠ .DtTester s d i) →
    __smtx_model_eval M (ts.foldl .Apply f) =
      (ts.map (__smtx_model_eval M)).foldl (__smtx_model_eval_apply M) (__smtx_model_eval M f)
  | [], _, _, _ => rfl
  | t :: ts, f, hsel, htest => by
    rw [List.foldl_cons, eval_foldl_apply (f := .Apply f t) (by simp) (by simp),
      eval_apply hsel htest]
    rfl

theorem native_string_lit_append (s t : String) :
    native_string_lit (s ++ t) = native_string_lit s ++ native_string_lit t := by
  simp [native_string_lit]

/-- Logos has a function for what a selector gives for a value of another constructor. -/
theorem Symbol.select_name (d : Datatype) (c k : Nat) (s : Srt) :
    native_string_lit (Symbol.select d c k s).name = native_wrong_apply_sel_id c k := by
  simp only [select, native_string_lit_append, native_wrong_apply_sel_id]

/-- Where the evaluator gives a value, Logos gives the same one. -/
theorem Op.eval_sound {M : SmtModel} {m : Model} (hm : Agree M m) {op : Op} {vs : List Val}
    {v : Val} (h : op.eval m vs = some v) {ts : List SmtTerm}
    (hts : List.Forall₂ (fun t u => __smtx_model_eval M t = Val.toSmt u) ts vs) :
    __smtx_model_eval M (op.toSmt ts) = v.toSmt := by
  have hmap : ts.map (__smtx_model_eval M) = vs.map Val.toSmt := by
    clear h
    induction hts with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, h, ih]
  unfold Op.eval at h
  split at h
  · cases hts
    simpa [Op.toSmt, __smtx_model_eval, Symbol.den, functionType] using hm.values _ _ _ rfl h
  · split at h
    · next hlen =>
      rw [Op.toSmt, eval_foldl_apply (by simp) (by simp), hmap]
      simpa [__smtx_model_eval, Symbol.den] using hm.values _ _ _ hlen h
    · simp at h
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
    obtain ⟨b, hb, hiff⟩ := distinctValue_eq (us := vs.map Val.toSmt) (List.pairwise_map.2
      (List.pairwise_of_forall fun u v => ⟨_, Val.eval_eq u v, by simp [Val.toSmt_iff]⟩))
    rw [Op.toSmt, eval_distinct, hmap, hb, Val.toSmt, SmtValue.Boolean.injEq, Bool.eq_iff_iff,
      hiff, List.pairwise_map]
    simp only [ne_eq, Val.toSmt_iff, decide_eq_true_eq]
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
    · next hk =>
      have := hm.values _ _ _ rfl h
      simpa [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_eq, native_veq, hk,
        __smtx_model_eval_ite, Symbol.den, Symbol.quotient, native_div_by_zero_id, functionType,
        Srt.toSmt] using this
    · next hk =>
      cases h
      simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_eq, native_veq, hk,
        __smtx_model_eval_ite, __smtx_model_eval_div_total, native_div_total]
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    split at h
    · next hk =>
      have := hm.values _ _ _ rfl h
      simpa [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_eq, native_veq, hk,
        __smtx_model_eval_ite, Symbol.den, Symbol.remainder, native_mod_by_zero_id, functionType,
        Srt.toSmt] using this
    · next hk =>
      cases h
      simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_eq, native_veq, hk,
        __smtx_model_eval_ite, __smtx_model_eval_mod_total, native_mod_total]
  · cases hts; cases h; simp [Op.toSmt, __smtx_model_eval, Val.toSmt, native_rat_to_real]
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    cases h
    simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_plus, native_rplus]
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    cases h
    simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_mult, native_rmult]
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    cases h
    simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_leq, native_rleq]
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    split at h
    · next hk =>
      have := hm.values _ _ _ rfl h
      simpa [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_eq, native_veq, hk,
        __smtx_model_eval_ite, Symbol.den, Symbol.ratio, native_qdiv_by_zero_id, functionType,
        Srt.toSmt, __smtx_to_real_coerce, native_mk_real] using this
    · next hk =>
      cases h
      simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, hb, __smtx_model_eval_eq, native_veq, hk,
        __smtx_model_eval_ite, __smtx_model_eval_qdiv_total, native_rdiv_total,
        __smtx_to_real_coerce, native_mk_real]
  · obtain _ | ⟨ha, _ | _⟩ := hts
    cases h
    simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, __smtx_model_eval_to_real,
      native_int_to_real]
  · obtain _ | ⟨ha, _ | _⟩ := hts
    cases h
    simp [Op.toSmt, __smtx_model_eval, Val.toSmt, ha, __smtx_model_eval_to_int,
      native_real_to_int]
    rfl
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
  · next vs d c =>
    cases h
    have := d.eval_construct (M := M) (c := c) (ts := ts)
      (f := .DtCons (native_string_lit d.name) d.block.toSmt c) (us := []) (by simp) (by simp)
      (by simp only [__smtx_model_eval]; rfl) (by
        intro t ht
        obtain ⟨v, _, h⟩ := Problem.exists_of_mem hts t ht
        exact h ▸ v.toSmt_ne_notValue)
    rw [Op.toSmt, this, List.nil_append, hmap, Val.toSmt, Val.allToSmt_eq]
  · next d c k e c' vs =>
    obtain _ | ⟨ha, _ | _⟩ := hts
    split at h
    · next ss hss =>
      split at h
      · simp at h
      · next he =>
        obtain rfl : e = d := by simpa using he
        simp only [Op.toSmt, __smtx_model_eval, ha, Val.toSmt, __smtx_model_eval_dt_sel, e.head_built,
          native_ite, native_veq, SmtValue.DtCons.injEq, true_and, decide_eq_true_eq]
        split at h
        · next hc =>
          subst hc
          split at h
          · next hlen =>
            obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
            have hlen' : (Val.allToSmt vs).length = ss.length := by simpa [Val.allToSmt_eq] using hlen
            have hk' : k < (Val.allToSmt vs).length := by simpa [Val.allToSmt_eq] using hk
            rw [ite_eq_left rfl, e.num_sels hss, ← hlen', Datatype.built, nth_foldl_apply _ _ hk']
            simp [Val.allToSmt_eq]
          · simp at h
        · next hc =>
          obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
          have := hm.values _ _ _ rfl h
          rw [ite_eq_right hc, e.typeof_selector hss, hs]
          rw [Symbol.den, Symbol.select_name] at this
          simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Val.toSmt] at this
          exact this
    · simp at h
  · next d c e c' vs =>
    obtain _ | ⟨ha, _ | _⟩ := hts
    split at h
    · next he =>
      subst he; cases h
      simp [Op.toSmt, __smtx_model_eval, ha, Val.toSmt, __smtx_model_eval_dt_tester, e.head_built,
        native_veq, beq_eq_decide]
    · simp at h
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    obtain ⟨hmap, hread⟩ := Val.read_sound h
    rw [Op.toSmt, __smtx_model_eval, ha, hb, hmap]
    simpa [__smtx_model_eval_select, __smtx_map_select] using hread
  · obtain _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩⟩ := hts
    obtain ⟨hmap, hwrite⟩ := Val.write_sound h
    rw [Op.toSmt, __smtx_model_eval, ha, hb, hc, hmap, hwrite]
    rfl
  · cases hts; cases h
    simp [Op.toSmt, __smtx_model_eval, Val.toSmt, Val.toSmt_nothing, mapOf_map]
  · obtain _ | ⟨ha, _ | _⟩ := hts
    split at h
    · next hproper =>
      cases h
      simp [Op.toSmt, __smtx_model_eval, ha, Val.toSmt, Val.toSmt_nothing, mapOf_map,
        __smtx_model_eval_set_singleton, (Val.isValueOf _ hproper).1]
    · simp at h
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    split at h
    · next s t hs =>
      split at h
      · next hproper =>
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
        have ht := (Val.isValueOf _ hproper).1
        rw [hs] at ht
        obtain ⟨n, hn, htn⟩ := eq_map_of_typeof ht
        exact SetOp.eval_sound hc (by rw [hn, mapOf_map, index_typeof htn]) ha hb
      · simp at h
    · simp at h
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    obtain ⟨_, hread⟩ := Val.read_sound h
    simpa [Op.toSmt, __smtx_model_eval, ha, hb, Val.toSmt, __smtx_model_eval_set_member,
      __smtx_map_select] using hread
  · next s a =>
    obtain _ | ⟨ha, _ | _⟩ := hts
    split at h
    · next hproper =>
      cases h
      obtain ⟨hproper, hs, hbase⟩ := hproper
      simp only [Op.toSmt, __smtx_model_eval, ha, Val.toSmt, __smtx_model_eval_set_singleton,
        __smtx_model_eval_eq, native_veq, SmtValue.Set.injEq, SmtValue.Boolean.injEq]
      have hvalue := Val.isValueOf a hproper
      rw [hs] at hvalue
      rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
      exact Val.isSingleton_iff hm.sorts hproper hs hbase
    · simp at h
  · next f =>
    obtain ⟨hf, hvs, huniq⟩ := TextOp.eval_spec h
    have hplain : vs.map Val.toSmt = vs.map Val.plain := by
      refine List.map_congr_left fun u hu => ?_
      obtain ⟨_, _, h⟩ := Problem.exists_of_mem hvs u hu
      exact h.toSmt_eq
    obtain ⟨w, hw, heval, hresult⟩ := f.eval_toSmt M hf (hmap.trans hplain) hvs
    rw [Op.toSmt, heval, ← huniq w hw, hresult.toSmt_eq]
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

/-- If the assertions evaluate to `true`, then some model of Logos makes them true. -/
theorem exists_true_of_holds {p : Problem} {m : Model} (h : p.holds m = true) :
    ∃ M, model_wf M ∧ p.True M := by
  obtain ⟨hm, h⟩ := p.holds_iff.1 h
  obtain ⟨M, hM, hm⟩ := exists_agree hm
  exact ⟨M, hM, fun a ha => den_of_valueOf hm a _ (h a ha)⟩

/-- A problem is satisfiable in Logos if some model makes its assertions true. -/
theorem sat_of_true {p : Problem} (hp : p.wellFormed = true) (h : ∃ M, model_wf M ∧ p.True M) :
    smt_satisfiability p.toSmt true := by
  obtain ⟨M, hM, h⟩ := h
  obtain ⟨b, hb, hiff⟩ := eval_toSmt hp hM
  exact .intro_true _ ⟨M, hM, by rw [hb, hiff.2 h]⟩

end Eremos
