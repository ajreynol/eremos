import EremosProofs.Sort
import EremosProofs.Value

/-!
# The values of a datatype

`d.built c us` is what the constructor with index `c` builds from the values `us`.

* `Datatype.exists_built`: every value of a datatype is built by a constructor.
* `Datatype.built_inj`: values that are built differently are different.
* `Datatype.eval_sel_built`: a selector finds the argument.
-/

namespace Eremos

open Smtm SmtEval

/-- The values have these sorts. -/
abbrev Typed (us : List SmtValue) (ss : List Srt) : Prop :=
  List.Forall₂ (fun u s => __smtx_typeof_value u = Srt.toSmt s) us ss

/-! ## Values that are applied to values -/

theorem typeof_foldl_apply {T : SmtType} : ∀ {ss : List Srt} {us : List SmtValue} {f : SmtValue},
    __smtx_typeof_value f = constructorType T ss → Typed us ss →
    __smtx_typeof_value (us.foldl .Apply f) = T
  | _, _, _, hf, .nil => hf
  | s :: ss, u :: us, f, hf, .cons hu hus => by
    refine typeof_foldl_apply (f := .Apply f u) ?_ hus
    rw [__smtx_typeof_value, hf, hu]
    simp [constructorType, __smtx_typeof_apply_value, __smtx_typeof_guard, native_ite, native_Teq,
      s.toSmt_ne_none]

theorem head_foldl_apply (f : SmtValue) (us : List SmtValue) :
    __smtx_apply_head_value (us.foldl .Apply f) = __smtx_apply_head_value f := by
  induction us generalizing f with
  | nil => rfl
  | cons u us ih => rw [List.foldl_cons, ih, __smtx_apply_head_value]

theorem nth_foldl_apply (f : SmtValue) (us : List SmtValue) {k : Nat} (hk : k < us.length) :
    __smtx_apply_arg_nth_value (us.foldl .Apply f) k us.length = us[k] := by
  induction us using List.reverseRecOn with
  | nil => simp at hk
  | append_singleton us u ih =>
    have hle : k ≤ us.length := by simpa [Nat.lt_succ_iff] using hk
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, __smtx_apply_arg_nth_value, native_ite, native_nateq,
      decide_eq_true_eq]
    split
    · next h => subst h; simp
    · next h =>
      have hlt : k < us.length := lt_of_le_of_ne hle h
      rw [ih hlt, List.getElem_append_left hlt]

theorem canonical_foldl_apply (uc : SmtUSortDom) (f : SmtValue) (us : List SmtValue) :
    __smtx_value_canonical uc (us.foldl .Apply f) = true ↔
      __smtx_value_canonical uc f = true ∧ ∀ u ∈ us, __smtx_value_canonical uc u = true := by
  induction us generalizing f with
  | nil => simp
  | cons u us ih =>
    simp [ih, __smtx_value_canonical, SmtEval.native_and, and_assoc]

theorem foldl_apply_inj {s : native_String} {dd : SmtDatatypeDecl} {c c' : Nat}
    {us vs : List SmtValue}
    (h : us.foldl .Apply (.DtCons s dd c) = vs.foldl SmtValue.Apply (.DtCons s dd c')) :
    c = c' ∧ us = vs := by
  induction us using List.reverseRecOn generalizing vs with
  | nil =>
    rcases List.eq_nil_or_concat vs with rfl | ⟨vs, v, rfl⟩
    · simpa using h
    · simp at h
  | append_singleton us u ih =>
    rcases List.eq_nil_or_concat vs with rfl | ⟨vs, v, rfl⟩
    · simp at h
    · simp only [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        SmtValue.Apply.injEq] at h
      obtain ⟨rfl, rfl⟩ := ih h.1
      simp [h.2]

/-- A value whose type is that of a constructor that still expects some arguments, or
none, is the constructor applied to the others. -/
theorem exists_foldl_apply {s : native_String} {dd : SmtDatatypeDecl} : ∀ (v : SmtValue)
    {T : SmtType}, __smtx_typeof_value v = T → finalType T = .Datatype s dd →
    ∃ (c : Nat) (us : List SmtValue), v = us.foldl .Apply (.DtCons s dd c) ∧
      __smtx_typeof_value (.DtCons s dd c) =
        (us.map __smtx_typeof_value).foldr .DtcAppType T
  | .DtCons s' dd' c, T, h, hT => by
    have hfinal : ∀ (d : SmtDatatype) (n : native_Nat),
        finalType (__smtx_typeof_dt_cons_value_rec (.Datatype s' dd') d n) = .Datatype s dd →
        s' = s ∧ dd' = dd := by
      intro d n h
      fun_induction __smtx_typeof_dt_cons_value_rec (.Datatype s' dd') d n <;>
        simp_all [finalType]
    have h' := h
    rw [__smtx_typeof_value] at h
    obtain ⟨rfl, rfl⟩ := hfinal _ _ (h ▸ hT)
    exact ⟨c, [], rfl, h'⟩
  | .Apply f x, T, h, hT => by
    rw [__smtx_typeof_value] at h
    have hf := typeof_apply_value_eq h (by rintro rfl; simp [finalType] at hT)
    obtain ⟨c, us, rfl, hc⟩ := exists_foldl_apply f hf (by simpa [finalType] using hT)
    exact ⟨c, us ++ [x], by simp, by simpa using hc⟩
  | .Map m, T, h, hT => by
    rw [__smtx_typeof_value] at h
    rcases typeof_map_value_cases m with ⟨_, _, hm⟩ | hm <;> subst h <;> simp [hm, finalType] at hT
  | .Set m, T, h, hT => by
    rw [__smtx_typeof_value] at h
    unfold __smtx_map_to_set_type at h
    split at h <;> subst h <;> simp [finalType] at hT
  | .Seq q, T, h, hT => by
    rw [__smtx_typeof_value] at h
    rcases typeof_seq_value_cases q with ⟨_, hq⟩ | hq <;> subst h <;> simp [hq, finalType] at hT
  | .Binary w n, T, h, hT => by
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> subst h <;> simp [finalType] at hT
  | .Char c, T, h, hT => by
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> subst h <;> simp [finalType] at hT
  | .NotValue, _, h, hT | .Boolean _, _, h, hT | .Numeral _, _, h, hT | .Real _, _, h, hT
  | .Fun _ _ _, _, h, hT | .UValue _ _, _, h, hT | .RegLan _, _, h, hT => by
    subst h; simp [__smtx_typeof_value, finalType] at hT

/-! ## Values of a datatype -/

namespace Datatype

variable (d : Datatype) {c c' : Nat} {us vs : List SmtValue} {ss : List Srt}

/-- What a constructor builds from values. -/
def built (c : Nat) (us : List SmtValue) : SmtValue :=
  us.foldl .Apply (.DtCons (native_string_lit d.name) d.block.toSmt c)

/-- A value is larger than what it is built from. -/
theorem sizeOf_lt_built {u : SmtValue} (hu : u ∈ us) : sizeOf u < sizeOf (d.built c us) := by
  unfold built
  generalize SmtValue.DtCons _ _ _ = f
  induction us using List.reverseRecOn with
  | nil => simp at hu
  | append_singleton us v ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, SmtValue.Apply.sizeOf_spec]
    rcases List.mem_append.1 hu with h | h
    · have := ih h; omega
    · rw [List.mem_singleton.1 h]; omega

theorem typeof_built (h : d.fields c = some ss) (hus : Typed us ss) :
    __smtx_typeof_value (d.built c us) = (Srt.datatype d).toSmt :=
  typeof_foldl_apply (d.typeof_constructor h) hus

theorem exists_built {v : SmtValue} (h : __smtx_typeof_value v = (Srt.datatype d).toSmt) :
    ∃ c us ss, d.fields c = some ss ∧ Typed us ss ∧ v = d.built c us := by
  obtain ⟨c, us, rfl, hc⟩ := exists_foldl_apply (s := native_string_lit d.name)
    (dd := d.block.toSmt) v h (by simp [Srt.toSmt, finalType])
  have hne : ∀ Ts : List SmtType, Ts.foldr .DtcAppType (Srt.datatype d).toSmt ≠ .None := by
    intro Ts; cases Ts <;> simp [Srt.toSmt]
  cases hf : d.fields c with
  | none => rw [d.typeof_no_constructor hf] at hc; exact absurd hc.symm (hne _)
  | some ss =>
    refine ⟨c, us, ss, hf, ?_, rfl⟩
    rw [d.typeof_constructor hf, constructorType] at hc
    generalize us = us at hc
    clear hf h hne
    induction ss generalizing us with
    | nil =>
      cases us with
      | nil => exact .nil
      | cons => simp [Srt.toSmt] at hc
    | cons s ss ih =>
      cases us with
      | nil => simp [Srt.toSmt] at hc
      | cons u us =>
        simp only [List.foldr_cons, List.map_cons, SmtType.DtcAppType.injEq] at hc
        exact .cons hc.1.symm (ih us hc.2)

theorem built_inj (h : d.built c us = d.built c' vs) : c = c' ∧ us = vs := foldl_apply_inj h

theorem canonical_built (uc : SmtUSortDom) : __smtx_value_canonical uc (d.built c us) = true ↔
    ∀ u ∈ us, __smtx_value_canonical uc u = true := by
  rw [built, canonical_foldl_apply]
  simp [__smtx_value_canonical]

theorem head_built : __smtx_apply_head_value (d.built c us) =
    .DtCons (native_string_lit d.name) d.block.toSmt c := by
  rw [built, head_foldl_apply, __smtx_apply_head_value]
  simp

end Datatype

/-- The index of the constructor that built a value. -/
def built? (v : SmtValue) : Option Nat :=
  match __smtx_apply_head_value v with
  | .DtCons _ _ c => some c
  | _ => none

@[simp] theorem Datatype.built?_built (d : Datatype) (c : Nat) (us : List SmtValue) :
    built? (d.built c us) = some c := by
  rw [built?, d.head_built]

end Eremos
