import Cpc.SmtModel

/-!
# The values of a type

Facts about Logos's typing of values, `__smtx_typeof_value`. Logos proves these
too, in modules that import its CPC checker, which Eremos does not depend on.
-/

namespace Eremos

open Smtm SmtEval

/-- What a partial application of a datatype constructor builds once it has all
of its arguments. -/
def finalType : SmtType → SmtType
  | .DtcAppType _ U => finalType U
  | T => T

/-- `T` is a datatype, or the type of an ill-typed value. -/
def IsDatatypeOrNone : SmtType → Prop
  | .Datatype _ _ | .None => True
  | _ => False

theorem finalType_typeof_dt_cons (s : native_String) (dd : SmtDatatypeDecl)
    (d : SmtDatatype) (n : native_Nat) :
    IsDatatypeOrNone (finalType (__smtx_typeof_dt_cons_value_rec (.Datatype s dd) d n)) := by
  fun_induction __smtx_typeof_dt_cons_value_rec (.Datatype s dd) d n <;>
    simp_all [finalType, IsDatatypeOrNone]

theorem typeof_map_value_cases (m : SmtMap) :
    (∃ A B, __smtx_typeof_map_value m = .Map A B) ∨ __smtx_typeof_map_value m = .None := by
  cases m with
  | default A e => exact .inl ⟨_, _, by rw [__smtx_typeof_map_value]⟩
  | cons i e m =>
    rw [__smtx_typeof_map_value]
    simp only [native_ite, native_Teq, decide_eq_true_eq]
    split
    · next h => exact .inl ⟨_, _, h.symm⟩
    · exact .inr rfl

theorem typeof_seq_value_cases (q : SmtSeq) :
    (∃ A, __smtx_typeof_seq_value q = .Seq A) ∨ __smtx_typeof_seq_value q = .None := by
  cases q with
  | empty A => exact .inl ⟨_, by rw [__smtx_typeof_seq_value]⟩
  | cons v q =>
    rw [__smtx_typeof_seq_value]
    simp only [native_ite, native_Teq, decide_eq_true_eq]
    split
    · next h => exact .inl ⟨_, h.symm⟩
    · exact .inr rfl

/-- An application has a type only if its function is a constructor that still
expects an argument. -/
theorem typeof_apply_value_eq {F X R : SmtType}
    (h : __smtx_typeof_apply_value F X = R) (hR : R ≠ .None) :
    ∃ A, F = .DtcAppType A R := by
  unfold __smtx_typeof_apply_value at h
  split at h
  · simp only [__smtx_typeof_guard, native_ite] at h
    split at h
    · exact absurd h.symm hR
    · split at h
      · exact ⟨_, by rw [h]⟩
      · exact absurd h.symm hR
  · exact absurd h.symm hR

/-- A value that still expects a constructor argument ends up in a datatype. -/
theorem finalType_of_typeof_app : ∀ (v : SmtValue) {A B : SmtType},
    __smtx_typeof_value v = .DtcAppType A B → IsDatatypeOrNone (finalType B)
  | .DtCons s dd n, A, B, h => by
    have := finalType_typeof_dt_cons s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    rw [__smtx_typeof_value] at h
    simpa [h, finalType] using this
  | .Apply f x, A, B, h => by
    rw [__smtx_typeof_value] at h
    obtain ⟨C, hf⟩ := typeof_apply_value_eq h (by simp)
    simpa [finalType] using finalType_of_typeof_app f hf
  | .Map m, A, B, h => by
    rw [__smtx_typeof_value] at h
    rcases typeof_map_value_cases m with ⟨_, _, hm⟩ | hm <;> simp [hm] at h
  | .Set m, A, B, h => by
    rw [__smtx_typeof_value] at h
    unfold __smtx_map_to_set_type at h
    split at h <;> simp at h
  | .Seq q, A, B, h => by
    rw [__smtx_typeof_value] at h
    rcases typeof_seq_value_cases q with ⟨_, hq⟩ | hq <;> simp [hq] at h
  | .Binary w n, A, B, h => by
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp at h
  | .Char c, A, B, h => by
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp at h
  | .NotValue, _, _, h | .Boolean _, _, _, h | .Numeral _, _, _, h | .Real _, _, _, h
  | .Fun _ _ _, _, _, h | .UValue _ _, _, _, h | .RegLan _, _, _, h => by
    simp [__smtx_typeof_value] at h

/-- The values of type `Bool` are `true` and `false`. -/
theorem eq_boolean_of_typeof {v : SmtValue} (h : __smtx_typeof_value v = .Bool) :
    ∃ b, v = .Boolean b := by
  cases v with
  | Boolean b => exact ⟨b, rfl⟩
  | DtCons s dd n =>
    have := finalType_typeof_dt_cons s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    rw [__smtx_typeof_value] at h
    simp [h, finalType, IsDatatypeOrNone] at this
  | Apply f x =>
    rw [__smtx_typeof_value] at h
    obtain ⟨A, hf⟩ := typeof_apply_value_eq h (by simp)
    simpa [finalType, IsDatatypeOrNone] using finalType_of_typeof_app f hf
  | Map m =>
    rw [__smtx_typeof_value] at h
    rcases typeof_map_value_cases m with ⟨_, _, hm⟩ | hm <;> simp [hm] at h
  | Set m =>
    rw [__smtx_typeof_value] at h
    unfold __smtx_map_to_set_type at h
    split at h <;> simp at h
  | Seq q =>
    rw [__smtx_typeof_value] at h
    rcases typeof_seq_value_cases q with ⟨_, hq⟩ | hq <;> simp [hq] at h
  | Binary w n =>
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp at h
  | Char c =>
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp at h
  | _ => simp [__smtx_typeof_value] at h

end Eremos
