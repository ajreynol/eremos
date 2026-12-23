import Cpc.Proofs.Canonical.TypeDefaultBasic
import EremosProofs.Value

/-!
# Models of Logos

A well-formed model gives every Boolean constant a Boolean and every integer
constant an integer (`lookup_bool`, `lookup_int`). Conversely, there is a
well-formed model for any choice of those values (`exists_model`).
-/

namespace Eremos

open Smtm SmtEval

theorem lookup_bool {M : SmtModel} (hM : model_wf M) (s : native_String) :
    ∃ b, native_model_lookup M s .Bool = .Boolean b :=
  eq_boolean_of_typeof (hM.1 false s .Bool (by decide +kernel))

theorem lookup_int {M : SmtModel} (hM : model_wf M) (s : native_String) :
    ∃ n, native_model_lookup M s .Int = .Numeral n :=
  eq_numeral_of_typeof (hM.1 false s .Int (by decide +kernel))

/-- Every uninterpreted sort has the size of the reals. -/
def realUSorts : SmtUSortDom := fun _ => Set.univ

theorem realUSorts_wf : usort_dom_wf realUSorts := fun _ =>
  ⟨Set.mem_univ _, fun _ n => ⟨(n : ModelId), Set.mem_univ _, le_abs_self _⟩⟩

/-- Logos's default value of a well-formed type is a canonical value of it. -/
theorem type_default_wf {T : SmtType} (h : __smtx_type_wf T = true) :
    __smtx_typeof_value (__smtx_type_default T) = T ∧
      __smtx_value_canonical realUSorts (__smtx_type_default T) = true := by
  unfold __smtx_type_wf at h
  split at h
  · constructor <;> decide +kernel
  · constructor <;> simp [__smtx_type_default, __smtx_typeof_value, __smtx_value_canonical]
  · simp only [__smtx_type_wf_component, SmtEval.native_and, Bool.and_eq_true] at h
    exact type_default_kernel realUSorts_wf T h.1 h.2

/-- The result type of a well-formed function type is well-formed. -/
theorem type_wf_result {A B : SmtType} (h : __smtx_type_wf (.FunType A B) = true) :
    __smtx_type_wf B = true := by
  simp only [__smtx_type_wf, SmtEval.native_and, Bool.and_eq_true] at h
  exact h.2

/-- There is a well-formed model with any given values for the Boolean and integer
constants. -/
theorem exists_model (b : native_String → Bool) (n : native_String → Int) :
    ∃ M : SmtModel, model_wf M ∧ ∀ s, native_model_lookup M s .Bool = .Boolean (b s) ∧
      native_model_lookup M s .Int = .Numeral (n s) := by
  let values : SmtModelKey → SmtValue := fun k =>
    match k.ty with
    | .Bool => .Boolean (b k.name)
    | .Int => .Numeral (n k.name)
    | T => __smtx_type_default T
  have hvalues : ∀ k, __smtx_type_wf k.ty = true → __smtx_typeof_value (values k) = k.ty ∧
      __smtx_value_canonical realUSorts (values k) = true := by
    rintro ⟨isVar, s, T⟩ hT
    dsimp only [values]
    split
    · next h => simp_all [__smtx_typeof_value, __smtx_value_canonical]
    · next h => simp_all [__smtx_typeof_value, __smtx_value_canonical]
    · exact type_default_wf hT
  refine ⟨⟨values, fun _ _ U _ => __smtx_type_default U, realUSorts⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun isVar s T hT => (hvalues ⟨isVar, s, T⟩ hT).1
  · exact fun isVar s T hT => (hvalues ⟨isVar, s, T⟩ hT).2
  · intro fid A B i hAB _
    simpa [native_eval_fun_apply, model_fun_lookup] using type_default_wf (type_wf_result hAB)
  · exact realUSorts_wf
  · exact fun s => ⟨rfl, rfl⟩

end Eremos
