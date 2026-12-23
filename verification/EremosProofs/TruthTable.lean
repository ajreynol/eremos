import Cpc.Proofs.ModelEval
import Eremos.TruthTable
import EremosProofs.Value

/-!
# Refutation by truth table is sound

`refute_sound` is stated on Logos's own notion of unsatisfiability: `t` is
`false` in every well-formed model.
-/

namespace Eremos.TruthTable

open Smtm SmtEval

theorem filter_mem_sublists (f : native_String → Bool) (l : List native_String) :
    l.filter f ∈ sublists l := by
  induction l with
  | nil => simp [sublists]
  | cons s l ih => by_cases h : f s <;> simp [sublists, h, ih]

/-- A model gives every Boolean constant the value `true` or `false`. -/
theorem lookup_bool {M : SmtModel} (hM : model_wf M) (s : native_String) :
    ∃ b, native_model_lookup M s .Bool = .Boolean b :=
  eq_boolean_of_typeof (hM.1 false s .Bool (by decide +kernel))

/-- If `trues` lists the constants in `known` that are true in `M`, then `eval`
agrees with the value of the term in `M`. -/
theorem eval_sound {M : SmtModel} {known trues : List native_String}
    (hM : ∀ s ∈ known, native_model_lookup M s .Bool = .Boolean (decide (s ∈ trues)))
    (t : SmtTerm) {b : Bool} (h : eval known trues t = some b) :
    __smtx_model_eval M t = .Boolean b := by
  fun_induction eval known trues t generalizing b with
  | case1 => simp_all [__smtx_model_eval]
  | case2 => simp_all [__smtx_model_eval]
  | case3 => simp at h
  | case4 a iha =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    simp [__smtx_model_eval, iha hx, __smtx_model_eval_not, native_not]
  | case5 a b iha ihb =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    simp [__smtx_model_eval, iha hx, ihb hy, __smtx_model_eval_and, SmtEval.native_and]
  | case6 a b iha ihb =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    simp [__smtx_model_eval, iha hx, ihb hy, __smtx_model_eval_or, SmtEval.native_or]
  | case7 => simp at h

/-- **Soundness.** A term that `refute` accepts is unsatisfiable. -/
theorem refute_sound {t : SmtTerm} (h : refute t = true) : smt_satisfiability t false := by
  refine .intro_false t fun M hM => ?_
  let isTrue s := decide (native_model_lookup M s .Bool = .Boolean true)
  have hrow := List.all_eq_true.1 h _ (filter_mem_sublists isTrue (atoms t))
  refine eval_sound (fun s hs => ?_) t (by simpa using hrow)
  obtain ⟨b, hb⟩ := lookup_bool hM s
  cases b <;> simp [isTrue, hb, hs]

end Eremos.TruthTable
