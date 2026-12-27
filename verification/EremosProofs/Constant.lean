import EremosProofs.Equality
import EremosProofs.Model

/-!
# Another value for a constant

`setReal` changes the value of a constant that is a real number. `Op.eval_setReal`: a term keeps its
value if it does not mention the constant.
-/

namespace Eremos

open Smtm SmtEval

/-- The model with the value `r` for the constant `x`, which is a real number. -/
def setReal (M : SmtModel) (x : String) (r : ℝ) : SmtModel :=
  { M with values := fun k =>
      if k = model_key (native_string_lit x) .Real then .Real r else M.values k }

section

variable {M : SmtModel} {x : String} {r : ℝ}

theorem setReal_wf (hM : model_wf M) : model_wf (setReal M x r) := by
  refine ⟨fun b n T hT => ?_, fun b n T hT => ?_, hM.2.2.1, hM.2.2.2⟩ <;> dsimp only [setReal] <;> split
  · next h => cases h; simp [__smtx_typeof_value]
  · exact hM.1 b n T hT
  · simp [__smtx_value_canonical]
  · exact hM.2.1 b n T hT

theorem setReal_lookup : native_model_lookup (setReal M x r) (native_string_lit x) .Real = .Real r := by
  simp [native_model_lookup, setReal]

theorem setReal_lookup_ne {n : native_String} {T : SmtType} (h : n = native_string_lit x → T ≠ .Real) :
    native_model_lookup (setReal M x r) n T = native_model_lookup M n T := by
  simp only [native_model_lookup, setReal, model_key, SmtModelKey.mk.injEq, true_and]
  exact ite_eq_right fun ⟨hn, hT⟩ => h hn hT

theorem setReal_lookup_fun {n : native_String} {A B : SmtType} :
    native_model_lookup (setReal M x r) n (.FunType A B) = native_model_lookup M n (.FunType A B) :=
  setReal_lookup_ne (by simp)

theorem setReal_apply (f a : SmtValue) :
    __smtx_model_eval_apply (setReal M x r) f a = __smtx_model_eval_apply M f a := rfl

theorem setReal_select (s : native_String) (dd : SmtDatatypeDecl) (c k : Nat) (a : SmtValue) :
    __smtx_model_eval_dt_sel (setReal M x r) s dd c k a = __smtx_model_eval_dt_sel M s dd c k a := by
  unfold __smtx_model_eval_dt_sel
  rw [setReal_lookup_fun]
  rfl

theorem setReal_difference (a b : SmtValue) : __smtx_map_diff (setReal M x r) a b = __smtx_map_diff M a b := rfl

-- There is a case for each operator and number of arguments.
set_option maxHeartbeats 600000 in
/-- Only a term that mentions the constant can have another value. -/
theorem Op.eval_setReal {op : Op} (hbinds : op.binds = none) (hconst : op ≠ .const x .real)
    (happly : ∀ f s, op ≠ .apply f [] s) {ts : List SmtTerm}
    (h : ∀ t ∈ ts, __smtx_model_eval (setReal M x r) t = __smtx_model_eval M t) :
    __smtx_model_eval (setReal M x r) (op.toSmt ts) = __smtx_model_eval M (op.toSmt ts) := by
  by_cases hdistinct : op = .distinct
  · subst hdistinct
    simp only [Op.toSmt, eval_distinct, List.map_congr_left h]
  by_cases hop : (∃ f ps s, op = .apply f ps s) ∨ ∃ d c, op = .construct d c
  · have key : ∀ (ts : List SmtTerm) (f : SmtTerm),
        (∀ t ∈ ts, __smtx_model_eval (setReal M x r) t = __smtx_model_eval M t) →
        (∀ s d i j, f ≠ .DtSel s d i j) → (∀ s d i, f ≠ .DtTester s d i) →
        __smtx_model_eval (setReal M x r) f = __smtx_model_eval M f →
        __smtx_model_eval (setReal M x r) (ts.foldl .Apply f) = __smtx_model_eval M (ts.foldl .Apply f) := by
      intro ts
      induction ts with
      | nil => intro f _ _ _ hf; exact hf
      | cons t ts ih =>
        intro f h hf hf' heq
        simp only [List.mem_cons, forall_eq_or_imp] at h
        refine ih _ h.2 (by simp) (by simp) ?_
        rw [eval_apply hf hf', eval_apply hf hf', h.1, heq, setReal_apply]
    rcases hop with ⟨f, ps, s, rfl⟩ | ⟨d, c, rfl⟩ <;> simp only [Op.toSmt]
    · refine key ts _ h (by simp) (by simp) ?_
      obtain _ | ⟨p, ps⟩ := ps
      · exact absurd rfl (happly f s)
      · simp only [__smtx_model_eval, functionType, List.foldr_cons, setReal_lookup_fun]
    · exact key ts _ h (by simp) (by simp) (by simp only [__smtx_model_eval])
  by_cases hsymbol : (∃ y s, op = .const y s) ∨ ∃ l s, op = .var l s
  · rcases hsymbol with ⟨y, s, rfl⟩ | ⟨l, s, rfl⟩ <;> cases ts <;> simp only [Op.toSmt, __smtx_model_eval]
    · refine setReal_lookup_ne fun hy hs => hconst ?_
      rw [native_string_lit_inj hy, Srt.toSmt_inj (hs.trans (rfl : _ = Srt.real.toSmt))]
    · simp [native_model_var_lookup, setReal, model_key]
  · have hmap := List.map_congr_left h
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ts⟩⟩⟩⟩ := ts
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
      cases op <;> first
        | (simp only [Op.toSmt, __smtx_model_eval]; done)
        | exact absurd rfl hdistinct
        | exact absurd (.inl ⟨_, _, _, rfl⟩) hop
        | exact absurd (.inr ⟨_, _, rfl⟩) hop
        | exact absurd (.inl ⟨_, _, rfl⟩) hsymbol
        | exact absurd (.inr ⟨_, _, rfl⟩) hsymbol
        | (simp [Op.binds] at hbinds; done)
        | (simp only [Op.toSmt, __smtx_model_eval, h, setReal_lookup_fun, setReal_apply, setReal_select,
            setReal_difference]; done)
        | exact WordUnary.eval_congr _ h
        | exact TextOp.eval_congr _ hmap
        | (rename_i f w; cases f <;>
            simp only [Op.toSmt, WordBinary.toSmt, __smtx_model_eval, h])
        | (rename_i f; cases f <;> simp only [Op.toSmt, SetOp.toSmt, __smtx_model_eval, h])

end

end Eremos
