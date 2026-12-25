import EremosProofs.Regex
import EremosProofs.Value

/-!
# Strings in Logos

A string is a sequence of characters in Logos, and most of its functions on strings look for a
regular expression. This file shows that the functions of Eremos are the same.
-/

namespace Eremos

open Smtm SmtEval
open scoped Computability

/-- The value in Logos of a string. -/
def textValue (s : Text) : SmtValue := .Seq (native_pack_string s)

/-- The characters of a string as values in Logos. -/
def chars (s : Text) : List SmtValue := s.map .Char

@[simp] theorem chars_nil : chars [] = [] := rfl
@[simp] theorem chars_cons (c : ℕ) (s : Text) : chars (c :: s) = .Char c :: chars s := rfl
@[simp] theorem chars_append (s t : Text) : chars (s ++ t) = chars s ++ chars t := List.map_append
@[simp] theorem length_chars (s : Text) : (chars s).length = s.length := List.length_map _

theorem chars_take (s : Text) (n : ℕ) : (chars s).take n = chars (s.take n) := (List.map_take).symm
theorem chars_drop (s : Text) (n : ℕ) : (chars s).drop n = chars (s.drop n) := (List.map_drop).symm

theorem chars_inj {s t : Text} (h : chars s = chars t) : s = t :=
  List.map_injective_iff.2 (fun _ _ h => by simpa using h) h

theorem native_unpack_pack (T : SmtType) : ∀ vs : List SmtValue,
    native_unpack_seq (native_pack_seq T vs) = vs
  | [] => rfl
  | v :: vs => by rw [native_pack_seq, native_unpack_seq, native_unpack_pack T vs]

theorem unpack_text (s : Text) : native_unpack_seq (native_pack_string s) = chars s :=
  native_unpack_pack _ _

theorem unpack_string (s : Text) : native_unpack_string (native_pack_string s) = s := by
  rw [native_unpack_string, unpack_text, chars, List.map_map]
  exact List.map_id'' (fun _ => rfl) s

theorem elem_typeof_pack (T : SmtType) : ∀ vs : List SmtValue,
    __smtx_elem_typeof_seq_value (native_pack_seq T vs) = T
  | [] => rfl
  | _ :: vs => by rw [native_pack_seq, __smtx_elem_typeof_seq_value, elem_typeof_pack T vs]

theorem pack_chars (s : Text) : native_pack_seq SmtType.Char (chars s) = native_pack_string s := rfl

theorem textValue_inj {s t : Text} (h : textValue s = textValue t) : s = t := by
  have := congrArg native_unpack_string (SmtValue.Seq.inj h)
  rwa [unpack_string, unpack_string] at this

theorem char_valid_iff {c : ℕ} : native_char_valid c = true ↔ c ≤ Text.maxChar := by
  simp [native_char_valid, native_z_max_code_point, Text.maxChar]

theorem typeof_text {s : Text} (h : s.valid = true) :
    __smtx_typeof_value (textValue s) = .Seq .Char := by
  rw [textValue, __smtx_typeof_value, native_pack_string]
  induction s with
  | nil => rfl
  | cons c s ih =>
    obtain ⟨hc, hs⟩ := Text.valid_cons.1 h
    have hc : __smtx_typeof_value (.Char c) = .Char := by
      simp [__smtx_typeof_value, native_ite, char_valid_iff.2 hc]
    simp only [List.map_cons, native_pack_seq, __smtx_typeof_seq_value, ih hs, hc, native_Teq,
      native_ite, decide_true, ite_true]

theorem canonical_text (uc : SmtUSortDom) {s : Text} (h : s.valid = true) :
    __smtx_value_canonical uc (textValue s) = true := by
  rw [textValue, __smtx_value_canonical, native_pack_string]
  induction s with
  | nil => rfl
  | cons c s ih =>
    obtain ⟨hc, hs⟩ := Text.valid_cons.1 h
    simp [native_pack_seq, __smtx_seq_canonical, ih hs, __smtx_value_canonical,
      SmtEval.native_and, char_valid_iff.2 hc]

/-- The sequences of characters in Logos are the strings. -/
theorem eq_text_of_typeof_seq : ∀ {q : SmtSeq}, __smtx_typeof_seq_value q = .Seq .Char →
    ∃ s : Text, s.valid = true ∧ q = native_pack_string s
  | .empty T, h => by
    simp only [__smtx_typeof_seq_value, SmtType.Seq.injEq] at h
    exact ⟨[], rfl, by rw [h]; rfl⟩
  | .cons v q, h => by
    simp only [__smtx_typeof_seq_value, native_ite, native_Teq, decide_eq_true_eq] at h
    split at h
    · next hv =>
      obtain ⟨s, hs, rfl⟩ := eq_text_of_typeof_seq h
      rw [h, SmtType.Seq.injEq] at hv
      obtain ⟨c, hc, rfl⟩ := eq_char_of_typeof hv
      exact ⟨c :: s, Text.valid_cons.2 ⟨char_valid_iff.1 hc, hs⟩, rfl⟩
    · simp at h

theorem eq_text_of_typeof {v : SmtValue} (h : __smtx_typeof_value v = .Seq .Char) :
    ∃ s : Text, s.valid = true ∧ v = textValue s := by
  obtain ⟨q, rfl, hq⟩ := eq_seq_of_typeof h
  obtain ⟨s, hs, rfl⟩ := eq_text_of_typeof_seq hq
  exact ⟨s, hs, rfl⟩

/-- A string that has a type is made of characters that SMT-LIB has. -/
theorem valid_of_typeof : ∀ {s : Text}, __smtx_typeof_value (textValue s) ≠ .None → s.valid = true
  | [], _ => rfl
  | c :: s, h => by
    rw [textValue, __smtx_typeof_value, native_pack_string] at h
    simp only [List.map_cons, native_pack_seq, __smtx_typeof_seq_value, native_ite, native_Teq,
      decide_eq_true_eq] at h
    split at h
    · next hv =>
      have hs : Text.valid s = true := valid_of_typeof (by
        rw [textValue, __smtx_typeof_value, native_pack_string]
        exact fun h' => h (h'.symm ▸ rfl))
      have ht := typeof_text hs
      rw [textValue, __smtx_typeof_value, native_pack_string] at ht
      rw [ht, SmtType.Seq.injEq] at hv
      obtain ⟨d, hd, hc⟩ := eq_char_of_typeof hv
      obtain rfl := SmtValue.Char.inj hc
      exact Text.valid_cons.2 ⟨char_valid_iff.1 hd, hs⟩
    · simp at h

/-! ## Regular expressions -/

theorem str_valid_iff {s : Text} : native_re_str_valid (chars s) = true ↔ s.valid = true := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [Text.valid_cons, ← ih, ← char_valid_iff]
    simp [native_re_str_valid, native_re_elem_valid]

/-- The sequences that an expression of Logos matches. -/
def den : SmtRegLan → Language SmtValue
  | .empty => 0
  | .epsilon => 1
  | .char v => {[v]}
  | .range lo hi => {w | ∃ v, w = [v] ∧ (native_re_elem_valid v && native_re_elem_valid lo &&
      native_re_elem_valid hi && impl_native_re_elem_le lo v && impl_native_re_elem_le v hi) = true}
  | .allchar => {w | ∃ v, w = [v] ∧ native_re_elem_valid v = true}
  | .concat r s => den r * den s
  | .union r s => den r + den s
  | .inter r s => {w | w ∈ den r ∧ w ∈ den s}
  | .star r => (den r)∗
  | .comp r => {w | w ∉ den r}

theorem nil_mem_den : ∀ {r : SmtRegLan}, native_re_nullable r = true ↔ [] ∈ den r
  | .empty => by simp [native_re_nullable, den, Language.notMem_zero]
  | .epsilon => by simp [native_re_nullable, den, Language.mem_one]
  | .char v => by
    simp only [native_re_nullable, Bool.false_eq_true, false_iff]
    exact fun h => by simpa using (Set.mem_singleton_iff.1 h)
  | .range _ _ => by
    simp only [native_re_nullable, Bool.false_eq_true, false_iff]
    rintro ⟨_, h, _⟩
    simp at h
  | .allchar => by
    simp only [native_re_nullable, Bool.false_eq_true, false_iff]
    rintro ⟨_, h, _⟩
    simp at h
  | .concat r s => by
    simp [native_re_nullable, den, Language.mem_mul, nil_mem_den (r := r), nil_mem_den (r := s)]
  | .union r s => by
    rw [native_re_nullable, Bool.or_eq_true, nil_mem_den, nil_mem_den, den, Language.mem_add]
  | .inter r s => by
    simp only [native_re_nullable, Bool.and_eq_true, nil_mem_den (r := r), nil_mem_den (r := s)]
    rfl
  | .star r => by simp [native_re_nullable, den, Language.nil_mem_kstar]
  | .comp r => by
    simp only [native_re_nullable, Bool.not_eq_true', ← Bool.not_eq_true, nil_mem_den (r := r)]
    rfl

theorem den_concat (r s : SmtRegLan) : den (native_re_concat r s) = den r * den s := by
  unfold native_re_concat
  split <;> simp [den]

theorem den_union (r s : SmtRegLan) : den (native_re_union r s) = den r + den s := by
  unfold native_re_union
  split
  · simp [den]
  · simp [den]
  · split
    · next h => simp [h]
    · rfl

theorem mem_den_inter {r s : SmtRegLan} {w : List SmtValue} :
    w ∈ den (native_re_inter r s) ↔ w ∈ den r ∧ w ∈ den s := by
  unfold native_re_inter
  split
  · simp [den, Language.notMem_zero]
  · simp [den, Language.notMem_zero]
  · split
    · next h => simp [h]
    · rfl

theorem mem_den_comp {r : SmtRegLan} {w : List SmtValue} :
    w ∈ den (native_re_comp r) ↔ w ∉ den r := by
  unfold native_re_comp
  split
  · next r => exact (not_not (a := w ∈ den r)).symm
  · rfl

theorem den_mult (r : SmtRegLan) : den (native_re_mult r) = (den r)∗ := by
  unfold native_re_mult
  split <;> simp [den]

theorem mem_den_deriv {v : SmtValue} : ∀ {r : SmtRegLan} {w : List SmtValue},
    w ∈ den (native_re_deriv v r) ↔ v :: w ∈ den r
  | .empty, w => by simp [native_re_deriv, den, Language.notMem_zero]
  | .epsilon, w => by simp [native_re_deriv, den, Language.notMem_zero, Language.mem_one]
  | .char u, w => by
    have : v :: w ∈ den (.char u) ↔ v = u ∧ w = [] := by
      rw [← List.cons_eq_cons]
      exact Set.mem_singleton_iff
    rw [this, native_re_deriv]
    split
    · next h => simp [den, h, Language.mem_one]
    · next h => simp [den, h, Language.notMem_zero]
  | .range lo hi, w => by
    have : v :: w ∈ den (.range lo hi) ↔ (native_re_elem_valid v && native_re_elem_valid lo &&
        native_re_elem_valid hi && impl_native_re_elem_le lo v && impl_native_re_elem_le v hi) = true
          ∧ w = [] := by
      constructor
      · rintro ⟨u, h, hu⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨hu, rfl⟩
      · rintro ⟨h, rfl⟩
        exact ⟨v, rfl, h⟩
    rw [this, native_re_deriv]
    split
    · next h => simp only [den, Language.mem_one, h, true_and]
    · next h => simp only [den, Language.notMem_zero, h, false_and, Bool.false_eq_true]
  | .allchar, w => by
    have : v :: w ∈ den .allchar ↔ native_re_elem_valid v = true ∧ w = [] := by
      constructor
      · rintro ⟨u, h, hu⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨hu, rfl⟩
      · rintro ⟨h, rfl⟩
        exact ⟨v, rfl, h⟩
    rw [this, native_re_deriv]
    split
    · next h => simp [den, h, Language.mem_one]
    · next h => simp [den, h, Language.notMem_zero]
  | .concat r s, w => by
    rw [native_re_deriv, den_union, den_concat, Language.mem_add, Language.mem_mul, den,
      Regex.cons_mem_mul]
    refine or_congr ?_ ?_
    · simp only [mem_den_deriv (r := r)]
      exact ⟨fun ⟨u, hu, v, hv, h⟩ => ⟨u, v, hu, hv, h⟩, fun ⟨u, v, hu, hv, h⟩ => ⟨u, hu, v, hv, h⟩⟩
    · rw [← nil_mem_den]
      split
      · next h => simp [h, mem_den_deriv (r := s)]
      · next h => simp [h, den, Language.notMem_zero]
  | .union r s, w => by
    rw [native_re_deriv, den_union, Language.mem_add, mem_den_deriv, mem_den_deriv, den,
      Language.mem_add]
  | .inter r s, w => by
    rw [native_re_deriv, mem_den_inter, mem_den_deriv, mem_den_deriv]
    rfl
  | .star r, w => by
    rw [native_re_deriv, den_concat, Language.mem_mul, den, Regex.cons_mem_star]
    simp only [mem_den_deriv (r := r)]
    exact ⟨fun ⟨u, hu, v, hv, h⟩ => ⟨u, v, hu, hv, h⟩, fun ⟨u, v, hu, hv, h⟩ => ⟨u, hu, v, hv, h⟩⟩
  | .comp r, w => by
    rw [native_re_deriv, mem_den_comp, mem_den_deriv]
    rfl

theorem nullable_foldl : ∀ (w : List SmtValue) (r : SmtRegLan),
    native_re_nullable (w.foldl (fun r v => native_re_deriv v r) r) = true ↔ w ∈ den r
  | [], _ => nil_mem_den
  | v :: w, r => by rw [List.foldl_cons, nullable_foldl w, mem_den_deriv]

/-- An expression of Logos matches the same strings. -/
def Matches (r : Regex) (l : SmtRegLan) : Prop :=
  ∀ s : Text, s.valid = true → (chars s ∈ den l ↔ s ∈ r.language)

theorem in_re_eq {r : Regex} {l : SmtRegLan} (h : Matches r l) {s : Text} (hs : s.valid = true) :
    native_str_in_re (chars s) l = r.accepts s := by
  rw [native_str_in_re, ite_eq_left (str_valid_iff.2 hs), Bool.eq_iff_iff, nullable_foldl, h s hs,
    Regex.accepts_iff hs]

theorem chars_eq_append {s : Text} {u v : List SmtValue} (h : u ++ v = chars s) :
    ∃ a b, s = a ++ b ∧ u = chars a ∧ v = chars b := by
  obtain ⟨a, b, h, hu, hv⟩ := List.map_eq_append_iff.1 h.symm
  exact ⟨a, b, h, hu.symm, hv.symm⟩

namespace Matches

theorem none : Matches .none native_re_none := fun s _ => by
  simp [native_re_none, den, Regex.language, Language.notMem_zero]

theorem den_of_list : ∀ s : Text, den (impl_native_re_of_list (chars s)) = {chars s}
  | [] => rfl
  | c :: s => by
    rw [chars_cons, impl_native_re_of_list, den_concat, den_of_list s]
    ext w
    rw [Language.mem_mul]
    constructor
    · rintro ⟨_, rfl, _, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨_, rfl, _, rfl, rfl⟩

theorem text (t : Text) : Matches (.text t) (native_str_to_re (chars t)) := fun s hs => by
  rw [native_str_to_re, den_of_list, Regex.mem_text, and_iff_left hs]
  exact ⟨chars_inj, fun h => h ▸ rfl⟩

theorem range {lo hi : ℕ} (hlo : lo ≤ Text.maxChar) (hhi : hi ≤ Text.maxChar) :
    Matches (.range lo hi) (native_re_range (chars [lo]) (chars [hi])) := fun s hs => by
  rw [Regex.mem_range]
  constructor
  · rintro ⟨v, h, hv⟩
    obtain ⟨c, hc, rfl⟩ : ∃ c, s = [c] ∧ v = .Char c := by
      match s, h with
      | [c], h => exact ⟨c, rfl, (List.cons.inj h).1.symm⟩
    simp only [native_re_elem_valid, impl_native_re_elem_le, Bool.and_eq_true, decide_eq_true_eq,
      char_valid_iff] at hv
    exact ⟨c, hc, hv.1.2, hv.2, hv.1.1.1.1⟩
  · rintro ⟨c, rfl, h1, h2, h3⟩
    refine ⟨.Char c, rfl, ?_⟩
    simp [native_re_elem_valid, impl_native_re_elem_le, char_valid_iff, *]

variable {r s : Regex} {l m : SmtRegLan}

theorem append (hr : Matches r l) (hs : Matches s m) :
    Matches (.append r s) (native_re_concat l m) := fun w hw => by
  rw [den_concat, Language.mem_mul, Regex.mem_append]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    obtain ⟨a, b, rfl, rfl, rfl⟩ := chars_eq_append h
    obtain ⟨ha, hb⟩ := Text.valid_append.1 hw
    exact ⟨a, (hr a ha).1 hu, b, (hs b hb).1 hv, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨ha', hb'⟩ := Text.valid_append.1 hw
    exact ⟨chars a, (hr a ha').2 ha, chars b, (hs b hb').2 hb, (chars_append a b).symm⟩

theorem union (hr : Matches r l) (hs : Matches s m) :
    Matches (.union r s) (native_re_union l m) := fun w hw => by
  rw [den_union, Language.mem_add, Regex.mem_union, hr w hw, hs w hw]

theorem inter (hr : Matches r l) (hs : Matches s m) :
    Matches (.inter r s) (native_re_inter l m) := fun w hw => by
  rw [mem_den_inter, Regex.mem_inter, hr w hw, hs w hw]

theorem comp (hr : Matches r l) : Matches (.comp r) (native_re_comp l) := fun w hw => by
  rw [mem_den_comp, Regex.mem_comp, hr w hw, and_iff_right hw]

theorem pow (hr : Matches r l) (n : ℕ) : ∀ w : Text, w.valid = true →
    (chars w ∈ den l ^ n ↔ w ∈ r.language ^ n) := by
  induction n with
  | zero =>
    intro w _
    simp only [pow_zero, Language.mem_one]
    exact ⟨fun h => chars_inj h, fun h => h ▸ rfl⟩
  | succ n ih =>
    intro w hw
    simp only [pow_succ, Language.mem_mul]
    constructor
    · rintro ⟨u, hu, v, hv, h⟩
      obtain ⟨a, b, rfl, rfl, rfl⟩ := chars_eq_append h
      obtain ⟨ha, hb⟩ := Text.valid_append.1 hw
      exact ⟨a, (ih a ha).1 hu, b, (hr b hb).1 hv, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨ha', hb'⟩ := Text.valid_append.1 hw
      exact ⟨chars a, (ih a ha').2 ha, chars b, (hr b hb').2 hb, (chars_append a b).symm⟩

theorem star (hr : Matches r l) : Matches (.star r) (native_re_mult l) := fun w hw => by
  rw [den_mult, Regex.language, Language.kstar_eq_iSup_pow, Language.kstar_eq_iSup_pow,
    Language.mem_iSup, Language.mem_iSup]
  exact exists_congr fun n => hr.pow n w hw

theorem deriv (hr : Matches r l) {c : ℕ} (hc : c ≤ Text.maxChar) :
    Matches (r.deriv c) (native_re_deriv (.Char c) l) := fun w hw => by
  rw [mem_den_deriv, Regex.mem_deriv hc, ← chars_cons]
  exact hr (c :: w) (Text.valid_cons.2 ⟨hc, hw⟩)

theorem nullable (hr : Matches r l) : native_re_nullable l = r.nullable := by
  rw [Bool.eq_iff_iff, nil_mem_den, Regex.nullable_iff]
  exact hr [] rfl

theorem shortest_from : ∀ {s : Text} {r : Regex} {l : SmtRegLan} (n : ℕ), s.valid = true →
    Matches r l → impl_native_re_prefix_match_len_go l (chars s) n = (r.shortest s).map (n + ·)
  | [], r, l, n, _, h => by
    simp only [chars_nil, impl_native_re_prefix_match_len_go, Regex.shortest, h.nullable]
    split <;> rfl
  | c :: s, r, l, n, hs, h => by
    obtain ⟨hc, hs⟩ := Text.valid_cons.1 hs
    simp only [chars_cons, impl_native_re_prefix_match_len_go, Regex.shortest, h.nullable]
    split
    · rfl
    · rw [shortest_from (n + 1) hs (h.deriv hc), Option.map_map]
      congr 1
      funext k
      simp only [Function.comp_apply]
      omega

theorem shortest (h : Matches r l) {s : Text} (hs : s.valid = true) :
    native_re_prefix_match_len? l (chars s) = r.shortest s := by
  rw [native_re_prefix_match_len?, shortest_from 0 hs h]
  simp

theorem shortestPositive (h : Matches r l) {s : Text} (hs : s.valid = true) :
    native_re_positive_prefix_match_len? l (chars s) = r.shortestPositive s := by
  cases s with
  | nil => rfl
  | cons c s =>
    obtain ⟨hc, hs⟩ := Text.valid_cons.1 hs
    rw [chars_cons, native_re_positive_prefix_match_len?, (h.deriv hc).shortest hs,
      Regex.shortestPositive]
    cases (r.deriv c).shortest s <;> rfl

theorem find (h : Matches r l) : ∀ {s : Text} (k : ℕ), s.valid = true →
    impl_native_re_find_idx_aux l (chars s) k = r.findFrom k s
  | [], k, hs => by
    unfold impl_native_re_find_idx_aux Regex.findFrom
    rw [h.shortest hs]
    cases r.shortest [] <;> rfl
  | c :: s, k, hs => by
    unfold impl_native_re_find_idx_aux Regex.findFrom
    rw [h.shortest hs]
    cases r.shortest (c :: s) with
    | none => exact h.find (k + 1) (Text.valid_cons.1 hs).2
    | some n => rfl

end Matches

theorem valid_drop {s : Text} (n : ℕ) (h : s.valid = true) : Text.valid (s.drop n) = true := by
  rw [Text.valid, List.all_eq_true] at *
  exact fun c hc => h c (List.mem_of_mem_drop hc)

theorem indexof_re_eq {r : Regex} {l : SmtRegLan} (h : Matches r l) {s : Text} (hs : s.valid = true)
    (i : ℤ) : native_str_indexof_re (chars s) l i = r.indexIn s i := by
  unfold native_str_indexof_re Regex.indexIn native_re_find_idx_from
  by_cases hi : i < 0
  · simp [hi]
  · simp only [hi, ite_false, false_or, length_chars, chars_drop,
      h.find i.toNat (valid_drop i.toNat hs)]
    have hiff : i.toNat ≤ s.length ↔ ¬(s.length : ℤ) < i := by omega
    simp only [hiff, ite_not]
    split
    · rfl
    · cases r.findFrom i.toNat (s.drop i.toNat) <;> rfl

theorem replace_re_eq {r : Regex} {l : SmtRegLan} (h : Matches r l) {s t : Text}
    (hs : s.valid = true) :
    native_str_replace_re (chars s) l (chars t) = chars (r.replaceIn s t) := by
  simp only [native_str_replace_re, Regex.replaceIn, native_re_find_idx_from, List.drop_zero,
    h.find 0 hs]
  cases r.findFrom 0 s with
  | none => rfl
  | some x => simp only [chars_take, chars_drop, chars_append]

theorem Regex.replaceFrom_skip (r : Regex) (t : Text) : ∀ (k : ℕ) (s : Text),
    r.replaceFrom t k s = r.replaceFrom t 0 (s.drop k)
  | 0, s => rfl
  | k + 1, [] => by simp [replaceFrom]
  | k + 1, c :: s => by rw [replaceFrom, replaceFrom_skip r t k s, List.drop_succ_cons]

theorem Regex.shortestPositive_pos {r : Regex} {s : Text} {n : ℕ} (h : r.shortestPositive s = some n) :
    0 < n := by
  cases s with
  | nil => simp [shortestPositive] at h
  | cons c s =>
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.1 h
    omega

theorem replace_re_all_eq {r : Regex} {l : SmtRegLan} (h : Matches r l) (t : Text) :
    ∀ (fuel : ℕ) (s : Text), s.length < fuel → s.valid = true →
      impl_native_re_replace_all_nonempty_list_aux fuel l (chars t) (chars s) =
        chars (r.replaceFrom t 0 s)
  | fuel + 1, s, hlen, hs => by
    simp only [impl_native_re_replace_all_nonempty_list_aux, h.shortestPositive hs]
    cases s with
    | nil => rfl
    | cons c s =>
      have hs' := (Text.valid_cons.1 hs).2
      simp only [List.length_cons] at hlen
      rw [Regex.replaceFrom]
      cases hn : r.shortestPositive (c :: s) with
      | none =>
        simp only [chars_cons]
        rw [replace_re_all_eq h t fuel s (by omega) hs']
      | some n =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Regex.shortestPositive_pos hn).ne'
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, chars_drop, List.drop_succ_cons,
          chars_append]
        rw [replace_re_all_eq h t fuel (s.drop m) (by simp; omega) (valid_drop m hs'),
          Regex.replaceFrom_skip r t m s]

end Eremos
