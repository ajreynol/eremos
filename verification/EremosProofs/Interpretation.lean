import Cpc.Proofs.Canonical.TypeDefaultBasic
import Cpc.Proofs.SmtValueOrder
import EremosProofs.Semantics
import Mathlib.Analysis.Real.Cardinality

/-!
# Logos has a model for any functions

A `Meaning` says what each symbol gives for a list of values, however it is computed.
`Meaning.model` is a well-formed model of Logos with these functions (`Meaning.model_wf`,
`Meaning.apply_eq`).

A function of Logos takes one argument at a time, and a model knows it by a number. So what
is left of a function after some arguments needs a number of its own. The numbers are real,
and there are enough of them for all lists of values (`exists_code`).
-/

namespace Eremos

open Smtm SmtEval SmtValueOrder

/-! ## Values of a type -/

/-- A value that a well-formed model can give to a constant of type `T`. -/
def IsValueOf (uc : SmtUSortDom) (T : SmtType) (v : SmtValue) : Prop :=
  __smtx_typeof_value v = T ∧ __smtx_value_canonical uc v = true

/-- Logos's default value of a well-formed type is a value of it. -/
theorem type_default_isValueOf {uc : SmtUSortDom} (huc : usort_dom_wf uc) {T : SmtType}
    (h : __smtx_type_wf T = true) : IsValueOf uc T (__smtx_type_default T) := by
  unfold __smtx_type_wf at h
  split at h
  · constructor <;> simp [__smtx_type_default, __smtx_typeof_value, __smtx_value_canonical,
      native_re_none, __smtx_re_canonical]
  · constructor <;> simp [__smtx_type_default, __smtx_typeof_value, __smtx_value_canonical]
  · simp only [__smtx_type_wf_component, SmtEval.native_and, Bool.and_eq_true] at h
    exact type_default_kernel huc T h.1 h.2

/-- The result type of a well-formed function type is well-formed. -/
theorem type_wf_result {A B : SmtType} (h : __smtx_type_wf (.FunType A B) = true) :
    __smtx_type_wf B = true := by
  simp only [__smtx_type_wf, SmtEval.native_and, Bool.and_eq_true] at h
  exact h.2

/-! ## A number for each list of values -/

/-- A key, written as a list from which it can be read again. -/
def flat : Key → List (ℕ ⊕ ℝ)
  | .atom n => [.inl (n + 1)]
  | .real r => [.inr r]
  | .pair a b => .inl 0 :: (flat a ++ flat b)

theorem flat_append_inj : ∀ {a b : Key} {k l : List (ℕ ⊕ ℝ)}, flat a ++ k = flat b ++ l →
    a = b ∧ k = l
  | .atom _, b, _, _, h => by cases b <;> simp_all [flat]
  | .real _, b, _, _, h => by cases b <;> simp_all [flat]
  | .pair a a', b, _, _, h => by
    cases b with
    | pair b b' =>
      simp only [flat, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨h₁, h⟩ := flat_append_inj h
      obtain ⟨h₂, h⟩ := flat_append_inj h
      exact ⟨by rw [h₁, h₂], h⟩
    | _ => simp [flat] at h

theorem flat_injective : Function.Injective flat := fun a b h =>
  (flat_append_inj (k := []) (l := []) (by simpa using h)).1

/-- There are enough real numbers for all keys, without `0`. -/
theorem exists_code : ∃ f : Key → ℝ, Function.Injective f ∧ ∀ k, f k ≠ 0 := by
  have h : Cardinal.mk Key ≤ Cardinal.mk ℝ := by
    refine (Cardinal.mk_le_of_injective flat_injective).trans ?_
    refine (Cardinal.mk_list_le_max _).trans ?_
    simp [Cardinal.mk_real, Cardinal.aleph0_le_continuum]
  obtain ⟨f⟩ := Cardinal.le_def _ _ |>.1 h
  refine ⟨fun k => f (.pair k k) - f (.atom 0), fun a b h => ?_, fun k => ?_⟩
  · simpa using f.injective (sub_left_injective h)
  · simp [sub_eq_zero]

noncomputable def code : Key → ModelId := exists_code.choose

theorem code_injective : Function.Injective code := exists_code.choose_spec.1

theorem code_ne_zero (k : Key) : code k ≠ 0 := exists_code.choose_spec.2 k

/-! ## The model -/

/-- A symbol that has been given some values. -/
structure Call where
  name : native_String
  /-- The type of the symbol. -/
  type : SmtType
  args : List SmtValue

namespace Call

noncomputable def key (c : Call) : Key :=
  .pair (stringKey c.name) (.pair (typeKey c.type) (fields (c.args.map valueKey)))

theorem fields_injective : Function.Injective fields := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp_all [fields]
  | cons k ks ih => intro b h; cases b <;> simp_all [fields]; exact ih (by simp_all)

theorem key_injective : Function.Injective key := by
  intro ⟨f, T, us⟩ ⟨g, U, vs⟩ h
  simp only [key, Key.pair.injEq] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  have h₁ := congrArg stringOfKey h₁
  have h₂ := congrArg typeOfKey h₂
  simp only [stringOfKey_stringKey, typeOfKey_typeKey, Option.some.injEq] at h₁ h₂
  rw [h₁, h₂, (List.map_injective_iff.2 valueKey_injective) (fields_injective h₃)]

end Call

/-- What each symbol gives for some values. Only what it gives for values of its parameters'
types matters, and only if that has its result's type. -/
abbrev Meaning := Call → SmtValue

namespace Meaning

variable (F : Meaning) (uc : SmtUSortDom)

open Classical in
/-- The value of a call whose type is `T`: what is left of the function, if it still
expects arguments. -/
noncomputable def value (c : Call) : SmtType → SmtValue
  | .FunType A B => .Fun (code c.key) A B
  | T => if IsValueOf uc T (F c) then F c else __smtx_type_default T

theorem value_isValueOf (huc : usort_dom_wf uc) (c : Call) {T : SmtType}
    (h : __smtx_type_wf T = true) : IsValueOf uc T (F.value uc c T) := by
  unfold value
  split
  · simp [IsValueOf, __smtx_typeof_value, __smtx_value_canonical]
  · split
    · assumption
    · exact type_default_isValueOf huc h

open Classical in
noncomputable def model : SmtModel where
  values k := if k.isVar then __smtx_type_default k.ty else F.value uc ⟨k.name, k.ty, []⟩ k.ty
  nativeFuns id _ B u :=
    if h : ∃ c : Call, code c.key = id then
      F.value uc { h.choose with args := h.choose.args ++ [u] } B
    else __smtx_type_default B
  usortDom := uc

theorem model_wf (huc : usort_dom_wf uc) : model_wf (F.model uc) := by
  have hvalues : ∀ isVar s T, __smtx_type_wf T = true →
      IsValueOf uc T ((F.model uc).values { isVar := isVar, name := s, ty := T }) := by
    intro isVar s T hT
    simp only [model]
    split
    · exact type_default_isValueOf huc hT
    · exact F.value_isValueOf uc huc _ hT
  refine ⟨fun v s T hT => (hvalues v s T hT).1, fun v s T hT => (hvalues v s T hT).2, ?_, huc⟩
  intro id A B u hAB _
  have hB := type_wf_result hAB
  change IsValueOf uc B _
  simp only [native_eval_fun_apply, model_fun_lookup, model]
  split
  · exact type_default_isValueOf huc hB
  · split
    · exact F.value_isValueOf uc huc _ hB
    · exact type_default_isValueOf huc hB

theorem eval_apply_value (c : Call) (A B : SmtType) {u : SmtValue} (hu : u ≠ .NotValue) :
    __smtx_model_eval_apply (F.model uc) (F.value uc c (.FunType A B)) u =
      F.value uc { c with args := c.args ++ [u] } B := by
  have happly : __smtx_model_eval_apply (F.model uc) (F.value uc c (.FunType A B)) u =
      native_eval_fun_apply (F.model uc) (code c.key) A B u := by
    simp only [value]
    unfold __smtx_model_eval_apply
    split <;> simp_all
  have h : ∃ c' : Call, code c'.key = code c.key := ⟨c, rfl⟩
  have hc : h.choose = c := Call.key_injective (code_injective h.choose_spec)
  rw [happly]
  simp only [native_eval_fun_apply, model_fun_lookup, model, native_default_fun_id, code_ne_zero,
    ite_false, dite_eq_left h, hc]

/-- Applying a symbol to values gives what the meaning says, if that has the right type. -/
theorem apply_eq (s : Srt) : ∀ (ps : List Srt) (c : Call) (us : List SmtValue),
    us.length = ps.length → (∀ u ∈ us, u ≠ .NotValue) →
    IsValueOf uc s.toSmt (F { c with args := c.args ++ us }) →
    us.foldl (__smtx_model_eval_apply (F.model uc)) (F.value uc c (functionType ps s)) =
      F { c with args := c.args ++ us }
  | [], c, [], _, _, h => by
    simp only [List.append_nil] at h ⊢
    simp only [functionType, List.foldr_nil, List.foldl_nil]
    cases s <;> simp only [Srt.toSmt, value] at h ⊢ <;> exact ite_eq_left h
  | p :: ps, c, u :: us, hlen, hne, h => by
    have := apply_eq s ps { c with args := c.args ++ [u] } us (by simpa using hlen)
      (fun u hu => hne u (by simp [hu])) (by simpa using h)
    simpa [functionType, F.eval_apply_value uc c _ _ (hne u (by simp))] using this

end Meaning

end Eremos
