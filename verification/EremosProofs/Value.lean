import EremosProofs.Word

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
expects an argument of this type. -/
theorem typeof_apply_value_eq {F X R : SmtType}
    (h : __smtx_typeof_apply_value F X = R) (hR : R ≠ .None) :
    F = .DtcAppType X R := by
  unfold __smtx_typeof_apply_value at h
  split at h
  · simp only [__smtx_typeof_guard, native_ite] at h
    split at h
    · exact absurd h.symm hR
    · split at h
      · next hT => rw [h, of_decide_eq_true hT]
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
    have hf := typeof_apply_value_eq h (by simp)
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

/-- A type whose values are neither maps, sets, sequences and characters nor built by
the constructors of a datatype. -/
def IsBasic (T : SmtType) : Prop := T = .Bool ∨ T = .Int ∨ (∃ w, T = .BitVec w) ∨
  (∃ A B, T = .FunType A B) ∨ (∃ s, T = .USort s) ∨ T = .Real

/-- The values of a basic type are Booleans, integers, bit-vectors, functions, those of declared
sorts, and real numbers. -/
theorem basic_value {v : SmtValue} {T : SmtType} (hT : IsBasic T) (h : __smtx_typeof_value v = T) :
    (∃ b, v = .Boolean b) ∨ (∃ n, v = .Numeral n) ∨ (∃ w n, v = .Binary w n) ∨
      (∃ e A B, v = .Fun e A B) ∨ (∃ s x, v = .UValue s x) ∨ ∃ x, v = .Real x := by
  have hNone : T ≠ .None := by rcases hT with rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp
  have hFinal : ¬ IsDatatypeOrNone (finalType T) := by
    rcases hT with rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp [finalType, IsDatatypeOrNone]
  cases v with
  | Boolean b => exact .inl ⟨b, rfl⟩
  | Numeral n => exact .inr (.inl ⟨n, rfl⟩)
  | Binary w n => exact .inr (.inr (.inl ⟨w, n, rfl⟩))
  | Fun e A B => exact .inr (.inr (.inr (.inl ⟨e, A, B, rfl⟩)))
  | UValue s x => exact .inr (.inr (.inr (.inr (.inl ⟨s, x, rfl⟩))))
  | Real x => exact .inr (.inr (.inr (.inr (.inr ⟨x, rfl⟩))))
  | DtCons s dd n =>
    have := finalType_typeof_dt_cons s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    rw [__smtx_typeof_value] at h
    exact absurd (h ▸ this) hFinal
  | Apply f x =>
    rw [__smtx_typeof_value] at h
    have hf := typeof_apply_value_eq h hNone
    exact absurd (finalType_of_typeof_app f hf) hFinal
  | Map m =>
    rw [__smtx_typeof_value] at h
    rcases typeof_map_value_cases m with ⟨_, _, hm⟩ | hm <;>
      rcases hT with rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp [hm] at h
  | Set m =>
    rw [__smtx_typeof_value] at h
    unfold __smtx_map_to_set_type at h
    split at h <;> rcases hT with rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp at h
  | Seq q =>
    rw [__smtx_typeof_value] at h
    rcases typeof_seq_value_cases q with ⟨_, hq⟩ | hq <;>
      rcases hT with rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp [hq] at h
  | Char c =>
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> rcases hT with rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp at h
  | _ => rcases hT with rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp [__smtx_typeof_value] at h

/-- The values of type `Bool` are `true` and `false`. -/
theorem eq_boolean_of_typeof {v : SmtValue} (h : __smtx_typeof_value v = .Bool) :
    ∃ b, v = .Boolean b := by
  rcases basic_value (.inl rfl) h with hv | ⟨n, rfl⟩ | ⟨w, n, rfl⟩ | ⟨e, A, B, rfl⟩ | ⟨s, x, rfl⟩ | ⟨x, rfl⟩
  · exact hv
  · simp [__smtx_typeof_value] at h
  · simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp at h
  · simp [__smtx_typeof_value] at h
  · simp [__smtx_typeof_value] at h
  · simp [__smtx_typeof_value] at h

/-- The values of type `Int` are the integers. -/
theorem eq_numeral_of_typeof {v : SmtValue} (h : __smtx_typeof_value v = .Int) :
    ∃ n, v = .Numeral n := by
  rcases basic_value (.inr (.inl rfl)) h with
    ⟨b, rfl⟩ | hv | ⟨w, n, rfl⟩ | ⟨e, A, B, rfl⟩ | ⟨s, x, rfl⟩ | ⟨x, rfl⟩
  · simp [__smtx_typeof_value] at h
  · exact hv
  · simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp at h
  · simp [__smtx_typeof_value] at h
  · simp [__smtx_typeof_value] at h
  · simp [__smtx_typeof_value] at h

/-- The values of type `Real` are the real numbers. -/
theorem eq_real_of_typeof {v : SmtValue} (h : __smtx_typeof_value v = .Real) : ∃ x, v = .Real x := by
  rcases basic_value (.inr (.inr (.inr (.inr (.inr rfl))))) h with
    ⟨b, rfl⟩ | ⟨n, rfl⟩ | ⟨w, n, rfl⟩ | ⟨e, A, B, rfl⟩ | ⟨s, x, rfl⟩ | hv
  · simp [__smtx_typeof_value] at h
  · simp [__smtx_typeof_value] at h
  · simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp at h
  · simp [__smtx_typeof_value] at h
  · simp [__smtx_typeof_value] at h
  · exact hv

/-- The values of a function type are functions of that type. -/
theorem eq_fun_of_typeof {v : SmtValue} {A B : SmtType} (h : __smtx_typeof_value v = .FunType A B) :
    ∃ e, v = .Fun e A B := by
  rcases basic_value (.inr (.inr (.inr (.inl ⟨A, B, rfl⟩)))) h with
    ⟨b, rfl⟩ | ⟨n, rfl⟩ | ⟨w, n, rfl⟩ | ⟨e, A', B', rfl⟩ | ⟨s, x, rfl⟩ | ⟨x, rfl⟩
  · simp [__smtx_typeof_value] at h
  · simp [__smtx_typeof_value] at h
  · simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp at h
  · simp only [__smtx_typeof_value, SmtType.FunType.injEq] at h
    exact ⟨e, by rw [h.1, h.2]⟩
  · simp [__smtx_typeof_value] at h
  · simp [__smtx_typeof_value] at h

/-- The values of an array type are lists of indices with their elements. -/
theorem eq_map_of_typeof {v : SmtValue} {A B : SmtType} (h : __smtx_typeof_value v = .Map A B) :
    ∃ m, v = .Map m ∧ __smtx_typeof_map_value m = .Map A B := by
  have hFinal : ¬ IsDatatypeOrNone (finalType (.Map A B)) := by simp [finalType, IsDatatypeOrNone]
  cases v with
  | Map m => exact ⟨m, rfl, by rwa [__smtx_typeof_value] at h⟩
  | Binary w n | Char c =>
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp at h
  | DtCons s dd n =>
    have := finalType_typeof_dt_cons s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    rw [__smtx_typeof_value] at h
    exact absurd (h ▸ this) hFinal
  | Apply f x =>
    rw [__smtx_typeof_value] at h
    exact absurd (finalType_of_typeof_app f (typeof_apply_value_eq h (by simp))) hFinal
  | Set m =>
    rw [__smtx_typeof_value] at h
    unfold __smtx_map_to_set_type at h
    split at h <;> simp at h
  | Seq q =>
    rw [__smtx_typeof_value] at h
    rcases typeof_seq_value_cases q with ⟨_, hq⟩ | hq <;> simp [hq] at h
  | _ => simp [__smtx_typeof_value] at h

/-- The values of a type of sets are maps to Booleans. -/
theorem eq_set_of_typeof {v : SmtValue} {A : SmtType} (h : __smtx_typeof_value v = .Set A) :
    ∃ m, v = .Set m ∧ __smtx_typeof_map_value m = .Map A .Bool := by
  have hFinal : ¬ IsDatatypeOrNone (finalType (.Set A)) := by simp [finalType, IsDatatypeOrNone]
  cases v with
  | Set m =>
    rw [__smtx_typeof_value] at h
    unfold __smtx_map_to_set_type at h
    split at h
    · next hm => rw [SmtType.Set.injEq] at h; exact ⟨m, rfl, by rw [hm, h]⟩
    · simp at h
  | Binary w n | Char c =>
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp at h
  | DtCons s dd n =>
    have := finalType_typeof_dt_cons s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    rw [__smtx_typeof_value] at h
    exact absurd (h ▸ this) hFinal
  | Apply f x =>
    rw [__smtx_typeof_value] at h
    exact absurd (finalType_of_typeof_app f (typeof_apply_value_eq h (by simp))) hFinal
  | Map m =>
    rw [__smtx_typeof_value] at h
    rcases typeof_map_value_cases m with ⟨_, _, hm⟩ | hm <;> simp [hm] at h
  | Seq q =>
    rw [__smtx_typeof_value] at h
    rcases typeof_seq_value_cases q with ⟨_, hq⟩ | hq <;> simp [hq] at h
  | _ => simp [__smtx_typeof_value] at h

/-- The values of a sequence type are sequences. -/
theorem eq_seq_of_typeof {v : SmtValue} {A : SmtType} (h : __smtx_typeof_value v = .Seq A) :
    ∃ q, v = .Seq q ∧ __smtx_typeof_seq_value q = .Seq A := by
  have hFinal : ¬ IsDatatypeOrNone (finalType (.Seq A)) := by simp [finalType, IsDatatypeOrNone]
  cases v with
  | Seq q => exact ⟨q, rfl, by rwa [__smtx_typeof_value] at h⟩
  | Binary w n | Char c =>
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp at h
  | DtCons s dd n =>
    have := finalType_typeof_dt_cons s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    rw [__smtx_typeof_value] at h
    exact absurd (h ▸ this) hFinal
  | Apply f x =>
    rw [__smtx_typeof_value] at h
    exact absurd (finalType_of_typeof_app f (typeof_apply_value_eq h (by simp))) hFinal
  | Set m =>
    rw [__smtx_typeof_value] at h
    unfold __smtx_map_to_set_type at h
    split at h <;> simp at h
  | Map m =>
    rw [__smtx_typeof_value] at h
    rcases typeof_map_value_cases m with ⟨_, _, hm⟩ | hm <;> simp [hm] at h
  | _ => simp [__smtx_typeof_value] at h

/-- The values of the type of characters are the code points that are valid. -/
theorem eq_char_of_typeof {v : SmtValue} (h : __smtx_typeof_value v = .Char) :
    ∃ c, native_char_valid c = true ∧ v = .Char c := by
  have hFinal : ¬ IsDatatypeOrNone (finalType .Char) := by simp [finalType, IsDatatypeOrNone]
  cases v with
  | Char c =>
    simp only [__smtx_typeof_value, native_ite] at h
    split at h
    · next hc => exact ⟨c, hc, rfl⟩
    · simp at h
  | Binary w n =>
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp at h
  | DtCons s dd n =>
    have := finalType_typeof_dt_cons s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    rw [__smtx_typeof_value] at h
    exact absurd (h ▸ this) hFinal
  | Apply f x =>
    rw [__smtx_typeof_value] at h
    exact absurd (finalType_of_typeof_app f (typeof_apply_value_eq h (by simp))) hFinal
  | Set m =>
    rw [__smtx_typeof_value] at h
    unfold __smtx_map_to_set_type at h
    split at h <;> simp at h
  | Map m =>
    rw [__smtx_typeof_value] at h
    rcases typeof_map_value_cases m with ⟨_, _, hm⟩ | hm <;> simp [hm] at h
  | Seq q =>
    rw [__smtx_typeof_value] at h
    rcases typeof_seq_value_cases q with ⟨_, hq⟩ | hq <;> simp [hq] at h
  | _ => simp [__smtx_typeof_value] at h

/-- The values of a declared sort are numbered by real numbers. -/
theorem eq_uvalue_of_typeof {v : SmtValue} {s : Nat} (h : __smtx_typeof_value v = .USort s) :
    ∃ x, v = .UValue s x := by
  rcases basic_value (.inr (.inr (.inr (.inr (.inl ⟨s, rfl⟩))))) h with
    ⟨b, rfl⟩ | ⟨n, rfl⟩ | ⟨w, n, rfl⟩ | ⟨e, A, B, rfl⟩ | ⟨t, x, rfl⟩ | ⟨x, rfl⟩
  · simp [__smtx_typeof_value] at h
  · simp [__smtx_typeof_value] at h
  · simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> simp at h
  · simp [__smtx_typeof_value] at h
  · simp only [__smtx_typeof_value, SmtType.USort.injEq] at h
    exact ⟨x, by rw [h]⟩
  · simp [__smtx_typeof_value] at h

theorem typeof_wordValue {w n : Nat} (h : n < 2 ^ w) :
    __smtx_typeof_value (wordValue w n) = .BitVec w := by
  have : (n : Int) % ((2 ^ w : Nat) : Int) = n := by
    rw [← Int.natCast_mod, Nat.mod_eq_of_lt h]
  simp only [__smtx_typeof_value, native_ite, SmtEval.native_and, native_zleq, native_zeq,
    native_mod_total, pow2_natCast, this, native_int_to_nat]
  simp

/-- The values of type `BitVec w` are the numbers below `2 ^ w`. -/
theorem eq_wordValue_of_typeof {v : SmtValue} {w : Nat} (h : __smtx_typeof_value v = .BitVec w) :
    ∃ n, n < 2 ^ w ∧ v = wordValue w n := by
  rcases basic_value (.inr (.inr (.inl ⟨w, rfl⟩))) h with
    ⟨b, rfl⟩ | ⟨n, rfl⟩ | ⟨u, n, rfl⟩ | ⟨e, A, B, rfl⟩ | ⟨s, x, rfl⟩ | ⟨x, rfl⟩
  · simp [__smtx_typeof_value] at h
  · simp [__smtx_typeof_value] at h
  · simp only [__smtx_typeof_value, native_ite] at h
    split at h
    · next hu =>
      simp only [SmtEval.native_and, native_zleq, native_zeq, native_mod_total, Bool.and_eq_true,
        decide_eq_true_eq] at hu
      obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le hu.1
      simp only [native_int_to_nat, SmtType.BitVec.injEq, Int.toNat_natCast] at h
      subst h
      rw [pow2_natCast] at hu
      have hu := of_decide_eq_true hu.2
      have hpos : (0 : Int) < ((2 ^ u : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos u
      have h0 := Int.emod_nonneg n hpos.ne'
      have h1 := Int.emod_lt_of_pos n hpos
      rw [← hu] at h0 h1
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      exact ⟨n, by exact_mod_cast h1, rfl⟩
    · simp at h
  · simp [__smtx_typeof_value] at h
  · simp [__smtx_typeof_value] at h
  · simp [__smtx_typeof_value] at h

end Eremos
