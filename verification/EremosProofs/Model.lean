import Cpc.Proofs.Canonical.TypeDefaultBasic
import EremosProofs.Meaning
import EremosProofs.Value

/-!
# Models of Logos

There is a well-formed model in which the constants have any values that are of
the right type and in canonical form (`exists_model`). `Agree` relates such a
model to one that Eremos found.
-/

namespace Eremos

open Smtm SmtEval

/-- Every uninterpreted sort has the size of the reals. -/
def realUSorts : SmtUSortDom := fun _ => Set.univ

theorem realUSorts_wf : usort_dom_wf realUSorts := fun _ =>
  ⟨Set.mem_univ _, fun _ n => ⟨(n : ModelId), Set.mem_univ _, le_abs_self _⟩⟩

/-- A value that a well-formed model can give to a constant of type `T`. -/
def IsValueOf (T : SmtType) (v : SmtValue) : Prop :=
  __smtx_typeof_value v = T ∧ __smtx_value_canonical realUSorts v = true

/-- Logos's default value of a well-formed type is a value of it. -/
theorem type_default_isValueOf {T : SmtType} (h : __smtx_type_wf T = true) :
    IsValueOf T (__smtx_type_default T) := by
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

/-- There is a well-formed model with the given values for the constants. -/
theorem exists_model (f : native_String → SmtType → SmtValue)
    (hf : ∀ s T, __smtx_type_wf T = true → IsValueOf T (f s T)) :
    ∃ M : SmtModel, model_wf M ∧ ∀ s T, native_model_lookup M s T = f s T := by
  refine ⟨⟨fun k => f k.name k.ty, fun _ _ U _ => __smtx_type_default U, realUSorts⟩,
    ⟨?_, ?_, ?_, realUSorts_wf⟩, fun _ _ => rfl⟩
  · exact fun _ s T hT => (hf s T hT).1
  · exact fun _ s T hT => (hf s T hT).2
  · intro fid A B i hAB _
    simpa [native_eval_fun_apply, model_fun_lookup, IsValueOf] using type_default_isValueOf (type_wf_result hAB)

/-! ## Models that Eremos finds -/

def Val.toSmt : Val → SmtValue
  | .bool b => .Boolean b
  | .int n => .Numeral n
  | .word w x => wordValue w x.toNat

theorem Val.isValueOf (v : Val) : IsValueOf v.srt.toSmt v.toSmt := by
  cases v with
  | word w x =>
    refine ⟨typeof_wordValue x.isLt, ?_⟩
    have := Nat.mod_eq_of_lt x.isLt
    simp only [toSmt, __smtx_value_canonical, native_ite, native_zleq, native_zeq, native_mod_total,
      pow2_natCast, ← Int.natCast_mod, this]
    simp
  | _ => simp [IsValueOf, srt, toSmt, Srt.toSmt, __smtx_typeof_value, __smtx_value_canonical]

theorem Srt.toSmt_inj {s t : Srt} (h : s.toSmt = t.toSmt) : s = t := by
  cases s <;> cases t <;> simp_all [toSmt]

theorem native_string_lit_inj {s t : String} (h : native_string_lit s = native_string_lit t) :
    s = t := by
  have : s.toList = t.toList :=
    (List.map_inj_right fun _ _ h => Char.toNat_inj.1 h).1 h
  exact String.toList_inj.1 this

/-- `M` gives a constant the value that `m` does, where `m` gives one. -/
def Agree (M : SmtModel) (m : Model) : Prop :=
  ∀ x s v, m.get x s = some v → native_model_lookup M (native_string_lit x) s.toSmt = v.toSmt

theorem Model.srt_get {m : Model} {x : String} {s : Srt} {v : Val} (h : m.get x s = some v) :
    v.srt = s := by
  unfold get at h
  split at h
  · split at h <;> simp_all
  · cases s <;> simp_all [Srt.default] <;> subst h <;> rfl

theorem exists_agree (m : Model) : ∃ M, model_wf M ∧ Agree M m := by
  classical
  let given (n : native_String) (T : SmtType) (v : Val) : Prop :=
    ∃ x s, native_string_lit x = n ∧ s.toSmt = T ∧ m.get x s = some v
  obtain ⟨M, hM, h⟩ := exists_model
    (fun n T => if h : ∃ v, given n T v then h.choose.toSmt else __smtx_type_default T) <| by
      intro n T hT
      split
      · next h =>
        obtain ⟨x, s, _, hs, hv⟩ := h.choose_spec
        have := Val.isValueOf h.choose
        rwa [Model.srt_get hv, hs] at this
      · exact type_default_isValueOf hT
  refine ⟨M, hM, fun x s v hv => ?_⟩
  have hgiven : ∃ v, given (native_string_lit x) s.toSmt v := ⟨v, x, s, rfl, rfl, hv⟩
  obtain ⟨x', s', hx, hs, hv'⟩ := hgiven.choose_spec
  rw [native_string_lit_inj hx, Srt.toSmt_inj hs, hv, Option.some.injEq] at hv'
  rw [h, dite_eq_left hgiven, ← hv']

end Eremos
