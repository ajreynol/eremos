import Cpc.Proofs.Canonical.Fresh
import Cpc.Proofs.SmtValueOrder
import EremosProofs.Sort
import EremosProofs.Value

/-!
# Values of arrays

An array in Logos is a list of indices with their values, and one value for all other indices. The
list is ordered, and has no index with that other value, so equal arrays are equal lists. Logos
calls such lists canonical, and every value in a model is.

* `lookup_update`: what a `store` changes.
* `map_ext`: arrays with the same values at all indices are equal.
* `those_spec`: what an operator on sets changes. A set is an array of Booleans.
-/

namespace Eremos

open Smtm SmtEval

variable {uc : SmtUSortDom}

open Classical in
theorem ite_veq {α : Type} (a b : SmtValue) (x y : α) :
    native_ite (native_veq a b) x y = if a = b then x else y := by
  simp [native_ite, native_veq]

theorem ite_vcmp {α : Type} (a b : SmtValue) (x y : α) :
    native_ite (native_vcmp a b) x y = if native_vcmp a b = true then x else y := rfl

/-! ## The order of the indices -/

theorem vcmp_ne {a b : SmtValue} (h : native_vcmp a b = true) : a ≠ b :=
  SmtValueOrder.lt_ne (by simpa [native_vcmp] using h)

theorem vcmp_trans {a b c : SmtValue} (hab : native_vcmp a b = true) (hbc : native_vcmp b c = true) :
    native_vcmp a c = true := by
  simp only [native_vcmp] at *
  exact SmtValueOrder.lt_trans hab hbc

theorem vcmp_flip {a b : SmtValue} (hne : a ≠ b) (h : native_vcmp a b = false) :
    native_vcmp b a = true := by
  simp only [native_vcmp] at *
  exact SmtValueOrder.lt_flip hne h

theorem canonical_cons {i e : SmtValue} {m : SmtMap} :
    __smtx_map_canonical uc (.cons i e m) = true ↔ __smtx_value_canonical uc i = true ∧
      __smtx_value_canonical uc e = true ∧ __smtx_map_canonical uc m = true ∧
        __smtx_map_entries_ordered_after i m = true ∧ e ≠ __smtx_map_get_default m := by
  simp [__smtx_map_canonical, SmtEval.native_and, native_not, native_veq, and_assoc]

theorem after_trans {i j : SmtValue} {m : SmtMap} (h : __smtx_map_entries_ordered_after i m = true)
    (hij : native_vcmp i j = true) : __smtx_map_entries_ordered_after j m = true := by
  cases m with
  | default => rfl
  | cons k e m => exact vcmp_trans h hij

/-- An index that comes before all others has the default value. -/
theorem lookup_of_after {i : SmtValue} : ∀ {m : SmtMap}, __smtx_map_canonical uc m = true →
    __smtx_map_entries_ordered_after i m = true → __smtx_map_lookup m i = __smtx_map_get_default m
  | .default _ _, _, _ => rfl
  | .cons j e m, hc, h => by
    have hc := canonical_cons.1 hc
    simp only [__smtx_map_lookup, ite_veq, vcmp_ne h, ite_false,
      __smtx_map_get_default]
    exact lookup_of_after hc.2.2.1 (after_trans hc.2.2.2.1 h)

/-! ## Changing one value -/

theorem default_update (d i e : SmtValue) : ∀ m : SmtMap,
    __smtx_map_get_default (__smtx_map_update_aux d m i e) = __smtx_map_get_default m
  | .default _ _ => by
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default, ite_veq]
    split <;> rfl
  | .cons j x m => by
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default, ite_veq, ite_vcmp]
    split
    · split <;> rfl
    · split
      · split <;> rfl
      · exact default_update d i e m

theorem lookup_update {i e : SmtValue} (j : SmtValue) : ∀ {m : SmtMap},
    __smtx_map_canonical uc m = true →
      __smtx_map_lookup (__smtx_map_update_aux (__smtx_map_get_default m) m i e) j =
        if j = i then e else __smtx_map_lookup m j
  | .default T d, _ => by
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default, ite_veq,
      __smtx_map_get_default]
    split
    · next h => subst h; simp [__smtx_map_lookup]
    · simp [__smtx_map_lookup, ite_veq, eq_comm]
  | .cons k x m, hc => by
    have hall := lookup_of_after (i := i) hc
    obtain ⟨_, _, hm, hafter, _⟩ := canonical_cons.1 hc
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default, ite_veq, ite_vcmp,
      __smtx_map_get_default] at hall ⊢
    split
    · next hk =>
      subst hk
      have := lookup_of_after hm hafter
      split
      · next h =>
        by_cases hj : j = k
        · simp [hj, this, h]
        · simp [hj, __smtx_map_lookup, ite_veq, Ne.symm hj]
      · by_cases hj : j = k
        · simp [hj, __smtx_map_lookup, ite_veq]
        · simp [hj, __smtx_map_lookup, ite_veq, Ne.symm hj]
    · next hk =>
      split
      · next hlt =>
        split
        · next h =>
          by_cases hj : j = i
          · subst hj; simp [hall hlt, h]
          · simp [hj]
        · by_cases hj : j = i
          · simp [hj, __smtx_map_lookup, ite_veq]
          · rw [__smtx_map_lookup]; simp [hj, ite_veq, Ne.symm hj]
      · have ih := lookup_update (i := i) (e := e) j hm
        simp only [__smtx_map_lookup, ite_veq, ih]
        by_cases hj : j = i
        · subst hj; simp [hk]
        · simp [hj]

theorem typeof_cons {i e : SmtValue} {m : SmtMap} {A B : SmtType} :
    __smtx_typeof_map_value (.cons i e m) = .Map A B ↔
      __smtx_typeof_value i = A ∧ __smtx_typeof_value e = B ∧ __smtx_typeof_map_value m = .Map A B := by
  simp only [__smtx_typeof_map_value, native_ite, native_Teq, decide_eq_true_eq]
  constructor
  · split
    · next h => intro hm; rw [hm] at h; simp only [SmtType.Map.injEq] at h; exact ⟨h.1, h.2, hm⟩
    · simp
  · rintro ⟨rfl, rfl, h⟩; simp [h]

theorem typeof_update {d i e : SmtValue} {A B : SmtType} (hi : __smtx_typeof_value i = A)
    (he : __smtx_typeof_value e = B) : ∀ {m : SmtMap}, __smtx_typeof_map_value m = .Map A B →
      __smtx_typeof_map_value (__smtx_map_update_aux d m i e) = .Map A B
  | .default T x, h => by
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default, ite_veq]
    split
    · exact h
    · exact typeof_cons.2 ⟨hi, he, h⟩
  | .cons j x m, h => by
    obtain ⟨hj, hx, hm⟩ := typeof_cons.1 h
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default, ite_veq, ite_vcmp]
    split
    · split
      · exact hm
      · exact typeof_cons.2 ⟨hi, he, hm⟩
    · split
      · split
        · exact h
        · exact typeof_cons.2 ⟨hi, he, h⟩
      · exact typeof_cons.2 ⟨hj, hx, typeof_update hi he hm⟩

theorem after_update {d i e k : SmtValue} (hik : native_vcmp i k = true) : ∀ {m : SmtMap},
    __smtx_map_canonical uc m = true → __smtx_map_entries_ordered_after k m = true →
      __smtx_map_entries_ordered_after k (__smtx_map_update_aux d m i e) = true
  | .default _ _, _, h => by
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default, ite_veq]
    split
    · exact h
    · exact hik
  | .cons j x m, hc, h => by
    obtain ⟨_, _, _, hafter, _⟩ := canonical_cons.1 hc
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default, ite_veq, ite_vcmp]
    split
    · split
      · exact after_trans hafter h
      · exact hik
    · split
      · split
        · exact h
        · exact hik
      · exact h

theorem canonical_update {i e : SmtValue} (hi : __smtx_value_canonical uc i = true)
    (he : __smtx_value_canonical uc e = true) : ∀ {m : SmtMap}, __smtx_map_canonical uc m = true →
      __smtx_map_canonical uc (__smtx_map_update_aux (__smtx_map_get_default m) m i e) = true
  | .default T x, hc => by
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default, ite_veq,
      __smtx_map_get_default]
    split
    · exact hc
    · next h => exact canonical_cons.2 ⟨hi, he, hc, rfl, Ne.symm h⟩
  | .cons j x m, hc => by
    obtain ⟨hj, hx, hm, hafter, hne⟩ := canonical_cons.1 hc
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default, ite_veq, ite_vcmp,
      __smtx_map_get_default]
    split
    · next h =>
      subst h
      split
      · exact hm
      · next h => exact canonical_cons.2 ⟨hi, he, hm, hafter, Ne.symm h⟩
    · next hji =>
      split
      · next hlt =>
        split
        · exact hc
        · next h => exact canonical_cons.2 ⟨hi, he, hc, hlt, Ne.symm h⟩
      · next hlt =>
        have hlt := vcmp_flip hji (by simpa using hlt)
        exact canonical_cons.2 ⟨hj, hx, canonical_update hi he hm, after_update hlt hm hafter,
          by rwa [default_update]⟩

/-! ## Values at an index -/

theorem typeof_default {A B : SmtType} : ∀ {m : SmtMap}, __smtx_typeof_map_value m = .Map A B →
    __smtx_typeof_value (__smtx_map_get_default m) = B
  | .default _ _, h => by
    simp only [__smtx_typeof_map_value, SmtType.Map.injEq] at h; exact h.2
  | .cons _ _ m, h => typeof_default (m := m) (typeof_cons.1 h).2.2

theorem canonical_default : ∀ {m : SmtMap}, __smtx_map_canonical uc m = true →
    __smtx_value_canonical uc (__smtx_map_get_default m) = true
  | .default _ _, h => by
    simp only [__smtx_map_canonical, SmtEval.native_and, Bool.and_eq_true] at h; exact h.2
  | .cons _ _ m, h => canonical_default (m := m) (canonical_cons.1 h).2.2.1

theorem typeof_lookup (i : SmtValue) {A B : SmtType} : ∀ {m : SmtMap},
    __smtx_typeof_map_value m = .Map A B → __smtx_typeof_value (__smtx_map_lookup m i) = B
  | .default _ _, h => typeof_default h
  | .cons _ _ _, h => by
    obtain ⟨_, he, hm⟩ := typeof_cons.1 h
    simp only [__smtx_map_lookup, ite_veq]
    split
    · exact he
    · exact typeof_lookup i hm

theorem canonical_lookup (i : SmtValue) : ∀ {m : SmtMap}, __smtx_map_canonical uc m = true →
    __smtx_value_canonical uc (__smtx_map_lookup m i) = true
  | .default _ _, h => canonical_default h
  | .cons _ _ _, h => by
    obtain ⟨_, he, hm, _, _⟩ := canonical_cons.1 h
    simp only [__smtx_map_lookup, ite_veq]
    split
    · exact he
    · exact canonical_lookup i hm

/-! ## Equal arrays -/

/-- Arrays with the same values everywhere are equal, if they have the same default. -/
theorem map_ext_of_lookup {A B : SmtType} : ∀ {m n : SmtMap}, __smtx_map_canonical uc m = true →
    __smtx_map_canonical uc n = true → __smtx_typeof_map_value m = .Map A B →
      __smtx_typeof_map_value n = .Map A B →
        __smtx_map_get_default m = __smtx_map_get_default n →
          (∀ i, __smtx_map_lookup m i = __smtx_map_lookup n i) → m = n
  | .default S d, .default T e, _, _, hS, hT, hd, _ => by
    simp only [__smtx_typeof_map_value, SmtType.Map.injEq] at hS hT
    simp only [__smtx_map_get_default] at hd
    rw [hS.1, hT.1, hd]
  | .default S d, .cons j e n, _, hn, _, _, hd, h => by
    have hne := (canonical_cons.1 hn).2.2.2.2
    have := h j
    simp only [__smtx_map_lookup, ite_veq, ite_true] at this
    simp only [__smtx_map_get_default] at hd
    exact absurd (this.symm.trans hd) hne
  | .cons j e m, .default T d, hm, _, _, _, hd, h => by
    have hne := (canonical_cons.1 hm).2.2.2.2
    have := h j
    simp only [__smtx_map_lookup, ite_veq, ite_true] at this
    simp only [__smtx_map_get_default] at hd
    exact absurd (this.trans hd.symm) hne
  | .cons i a m, .cons j b n, hm, hn, hS, hT, hd, h => by
    have hm' := canonical_cons.1 hm
    have hn' := canonical_cons.1 hn
    simp only [__smtx_map_get_default] at hd
    -- The first index of one of them is not one of the other's.
    have key : ∀ {i j a b : SmtValue} {m n : SmtMap}, __smtx_map_canonical uc (.cons i a m) = true →
        __smtx_map_canonical uc (.cons j b n) = true →
          __smtx_map_get_default m = __smtx_map_get_default n →
            __smtx_map_lookup (.cons i a m) j = __smtx_map_lookup (.cons j b n) j →
              native_vcmp i j = true → False := by
      intro i j a b m n hm hn hd h hij
      have := lookup_of_after hm hij
      rw [h] at this
      simp only [__smtx_map_lookup, ite_veq, ite_true,
        __smtx_map_get_default] at this
      exact (canonical_cons.1 hn).2.2.2.2 (this.trans hd)
    by_cases hij : i = j
    · subst hij
      have hab := h i
      simp only [__smtx_map_lookup, ite_veq, ite_true] at hab
      subst hab
      rw [map_ext_of_lookup hm'.2.2.1 hn'.2.2.1 (typeof_cons.1 hS).2.2 (typeof_cons.1 hT).2.2 hd
        fun k => ?_]
      by_cases hk : i = k
      · subst hk
        rw [lookup_of_after hm'.2.2.1 hm'.2.2.2.1, lookup_of_after hn'.2.2.1 hn'.2.2.2.1, hd]
      · simpa [__smtx_map_lookup, ite_veq, hk] using h k
    · cases hlt : native_vcmp i j with
      | true => exact (key hm hn hd (h j) hlt).elim
      | false => exact (key hn hm hd.symm (h i).symm (vcmp_flip hij hlt)).elim

/-- An index that is not a value of the type of the indices has the default value. -/
theorem lookup_of_not_ranges {A B : SmtType} {i : SmtValue}
    (hi : ¬(__smtx_typeof_value i = A ∧ __smtx_value_canonical uc i = true)) : ∀ {m : SmtMap},
      __smtx_map_canonical uc m = true → __smtx_typeof_map_value m = .Map A B →
        __smtx_map_lookup m i = __smtx_map_get_default m
  | .default _ _, _, _ => rfl
  | .cons j e m, hc, h => by
    obtain ⟨hj, _, hm⟩ := typeof_cons.1 h
    have hc := canonical_cons.1 hc
    have hne : j ≠ i := by rintro rfl; exact hi ⟨hj, hc.1⟩
    simp only [__smtx_map_lookup, ite_veq, hne, ite_false,
      __smtx_map_get_default]
    exact lookup_of_not_ranges hi hc.2.2.1 hm

/-- The default value is that of the type, if the indices have finitely many values. -/
theorem default_of_finite {A B : SmtType} (hA : __smtx_is_finite_type uc A = true) :
    ∀ {m : SmtMap}, __smtx_map_canonical uc m = true → __smtx_typeof_map_value m = .Map A B →
      __smtx_map_get_default m = __smtx_type_default B
  | .default T d, hc, h => by
    simp only [__smtx_typeof_map_value, SmtType.Map.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [__smtx_map_canonical, __smtx_map_default_canonical, SmtEval.native_and, native_ite, hA,
      ite_true, native_veq, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1
  | .cons _ _ m, hc, h =>
    default_of_finite (m := m) hA (canonical_cons.1 hc).2.2.1 (typeof_cons.1 h).2.2

/-- **Extensionality.** Only the values of the type of the indices matter. -/
theorem map_ext (huc : usort_dom_wf uc) {A B : SmtType} (hA : __smtx_type_wf_component A = true)
    {m n : SmtMap} (hm : __smtx_map_canonical uc m = true) (hn : __smtx_map_canonical uc n = true)
    (hS : __smtx_typeof_map_value m = .Map A B) (hT : __smtx_typeof_map_value n = .Map A B)
    (h : ∀ i, __smtx_typeof_value i = A → __smtx_value_canonical uc i = true →
      __smtx_map_lookup m i = __smtx_map_lookup n i) : m = n := by
  have hd : __smtx_map_get_default m = __smtx_map_get_default n := by
    cases hfin : __smtx_is_finite_type uc A with
    | true => rw [default_of_finite hfin hm hS, default_of_finite hfin hn hT]
    | false =>
      simp only [__smtx_type_wf_component, SmtEval.native_and, Bool.and_eq_true] at hA
      obtain ⟨i, hi, hc, h1, h2⟩ := fresh_default_lookup_for_infinite_map_domain huc m n A B hS hT
        hm hn hA.1 hA.2 hfin
      rw [← h1, ← h2, h i hi hc]
  refine map_ext_of_lookup hm hn hS hT hd fun i => ?_
  by_cases hi : __smtx_typeof_value i = A ∧ __smtx_value_canonical uc i = true
  · exact h i hi.1 hi.2
  · rw [lookup_of_not_ranges hi hm hS, lookup_of_not_ranges hi hn hT, hd]

/-! ## Sets -/

/-- The array has a Boolean everywhere, and `false` where nothing says what it has. -/
def IsSet (uc : SmtUSortDom) (A : SmtType) (m : SmtMap) : Prop :=
  __smtx_typeof_map_value m = .Map A .Bool ∧ __smtx_map_canonical uc m = true ∧
    __smtx_map_get_default m = .Boolean false

theorem isSet_iff {A : SmtType} {m : SmtMap} : IsSet uc A m ↔
    __smtx_typeof_value (.Set m) = .Set A ∧ __smtx_value_canonical uc (.Set m) = true := by
  simp only [IsSet, __smtx_typeof_value, __smtx_value_canonical, SmtEval.native_and, native_veq,
    Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_left fun _ => ⟨fun h => by rw [h]; rfl, fun h => ?_⟩
  unfold __smtx_map_to_set_type at h
  split at h
  · next hm => rw [SmtType.Set.injEq] at h; rw [hm, h]
  · simp at h

theorem isSet_empty (A : SmtType) : IsSet uc A (.default A (.Boolean false)) := by
  simp [IsSet, __smtx_typeof_map_value, __smtx_typeof_value, __smtx_map_canonical,
    __smtx_map_default_canonical, SmtEval.native_and, __smtx_value_canonical, native_ite, native_veq,
    __smtx_type_default, __smtx_map_get_default]

/-- Whether something is in a set. -/
def Has (m : SmtMap) (x : SmtValue) : Prop := __smtx_map_lookup m x = .Boolean true

theorem IsSet.lookup {A : SmtType} {m : SmtMap} (h : IsSet uc A m) (x : SmtValue) :
    ∃ b : Bool, __smtx_map_lookup m x = .Boolean b ∧ (b = true ↔ Has m x) := by
  obtain ⟨b, hb⟩ := eq_boolean_of_typeof (typeof_lookup x h.1)
  exact ⟨b, hb, by simp [Has, hb]⟩

/-- Sets with the same elements are equal. -/
theorem IsSet.ext {A : SmtType} {m n : SmtMap} (hm : IsSet uc A m) (hn : IsSet uc A n)
    (h : ∀ x, Has m x ↔ Has n x) : m = n := by
  refine map_ext_of_lookup hm.2.1 hn.2.1 hm.1 hn.1 (hm.2.2.trans hn.2.2.symm) fun x => ?_
  obtain ⟨a, ha, ha'⟩ := hm.lookup x
  obtain ⟨b, hb, hb'⟩ := hn.lookup x
  rw [ha, hb, Bool.eq_iff_iff.2 (ha'.trans ((h x).trans hb'.symm))]

theorem isSet_insert {A : SmtType} {m : SmtMap} {x : SmtValue} (hm : IsSet uc A m)
    (hx : __smtx_typeof_value x = A) (hc : __smtx_value_canonical uc x = true) :
    IsSet uc A (__smtx_map_update_aux (__smtx_map_get_default m) m x (.Boolean true)) ∧
      ∀ y, Has (__smtx_map_update_aux (__smtx_map_get_default m) m x (.Boolean true)) y ↔
        y = x ∨ Has m y := by
  refine ⟨⟨typeof_update hx (by simp [__smtx_typeof_value]) hm.1,
    canonical_update hc (by simp [__smtx_value_canonical]) hm.2.1, by rw [default_update, hm.2.2]⟩,
    fun y => ?_⟩
  rw [Has, lookup_update y hm.2.1]
  by_cases h : y = x <;> simp [h, Has]

theorem has_singleton {x : SmtValue} {A : SmtType} (y : SmtValue) :
    Has (.cons x (.Boolean true) (.default A (.Boolean false))) y ↔ y = x := by
  simp [Has, __smtx_map_lookup, ite_veq, eq_comm]

theorem isSet_singleton {x : SmtValue} {A : SmtType} (hx : __smtx_typeof_value x = A)
    (hc : __smtx_value_canonical uc x = true) :
    IsSet uc A (.cons x (.Boolean true) (.default A (.Boolean false))) := by
  have := (isSet_insert (isSet_empty (uc := uc) A) hx hc).1
  simpa [__smtx_map_update_aux, __smtx_map_update_aux_no_default, __smtx_map_get_default,
    native_ite, native_veq] using this

/-- Logos goes through the elements of the first set, and adds some to a third one. -/
theorem those_spec {A : SmtType} (inter : Bool) {n : SmtMap} : ∀ {m k : SmtMap}, IsSet uc A m →
    IsSet uc A k → IsSet uc A (__smtx_set_op_rec inter m n k) ∧
      ∀ x, Has (__smtx_set_op_rec inter m n k) x ↔ Has k x ∨ Has m x ∧ (Has n x ↔ inter = true)
  | .default T d, k, hm, hk => by
    have hd : d = .Boolean false := hm.2.2
    simp [__smtx_set_op_rec, hk, Has, __smtx_map_lookup, hd]
  | .cons e b m, k, hm, hk => by
    obtain ⟨ht, hb, htm⟩ := typeof_cons.1 hm.1
    obtain ⟨he, _, hcm, hafter, hne⟩ := canonical_cons.1 hm.2.1
    have hm' : IsSet uc A m := ⟨htm, hcm, hm.2.2⟩
    obtain ⟨b, rfl⟩ := eq_boolean_of_typeof hb
    have hbase : __smtx_map_get_default m = .Boolean false := hm'.2.2
    obtain rfl : b = true := by
      cases b
      · exact absurd hbase.symm hne
      · rfl
    have hhas : ∀ x, Has (.cons e (.Boolean true) m) x ↔ x = e ∨ Has m x := by
      intro x
      simp only [Has, __smtx_map_lookup, ite_veq]
      by_cases h : e = x
      · simp [h]
      · simp [h, Ne.symm h]
    rw [__smtx_set_op_rec]
    have hiff : native_iff (native_veq (__smtx_map_lookup n e) (.Boolean true)) inter = true ↔
        (Has n e ↔ inter = true) := by
      cases inter <;> simp [native_iff, native_veq, Has]
    by_cases h : Has n e ↔ inter = true
    · rw [native_ite, ite_eq_left (hiff.2 h)]
      obtain ⟨hset, hadd⟩ := isSet_insert hk ht he
      obtain ⟨h1, h2⟩ := those_spec inter (n := n) hm' hset
      refine ⟨h1, fun x => ?_⟩
      rw [h2, hadd, hhas]
      by_cases hx : x = e
      · subst hx; simp [h]
      · simp [hx]
    · rw [native_ite, ite_eq_right fun h' => h (hiff.1 h')]
      obtain ⟨h1, h2⟩ := those_spec inter (n := n) hm' hk
      refine ⟨h1, fun x => ?_⟩
      rw [h2, hhas]
      by_cases hx : x = e
      · subst hx; simp [h]
      · simp [hx]

theorem index_typeof {A B : SmtType} {m : SmtMap} (h : __smtx_typeof_map_value m = .Map A B) :
    __smtx_index_typeof_map (__smtx_typeof_map_value m) = A := by
  rw [h]; rfl

end Eremos
