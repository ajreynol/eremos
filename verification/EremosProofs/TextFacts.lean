import EremosProofs.TextOp

/-!
# What functions on strings give

These facts are about positions, lengths and characters. The axioms of `Eremos/Cover/TextAxioms.lean` are
made of them.
-/

namespace Eremos.Text

/-! ## Parts -/

theorem substr_of_nonneg {s : Text} {i n : ℤ} (hi : 0 ≤ i) :
    s.substr i n = (s.drop i.toNat).take n.toNat := by
  unfold substr
  split
  · have : n.toNat = 0 := by omega
    rw [this, List.take_zero]
  · rfl

theorem substr_of_neg {s : Text} {i n : ℤ} (hi : i < 0) : s.substr i n = [] := by
  simp [substr, hi]

theorem length_substr (s : Text) (i n : ℤ) : ((s.substr i n).length : ℤ) =
    if i < 0 ∨ n ≤ 0 then 0 else min n (max 0 (s.length - i)) := by
  unfold substr
  split
  · rfl
  · rw [List.length_take, List.length_drop]; omega

theorem getElem?_substr (s : Text) (i n : ℤ) (k : ℕ) : (s.substr i n)[k]? =
    if i < 0 ∨ n ≤ k then none else s[i.toNat + k]? := by
  by_cases hi : i < 0
  · simp [substr_of_neg hi, hi]
  · rw [substr_of_nonneg (not_lt.1 hi), List.getElem?_take, List.getElem?_drop]
    split <;> split <;> first | rfl | omega

/-- A part is what is looked for if that is there. -/
theorem substr_eq_iff {s t : Text} {j : ℕ} :
    s.substr j t.length = t ↔ t <+: s.drop j := by
  rw [substr_of_nonneg (by omega), Int.toNat_natCast, Int.toNat_natCast, List.prefix_iff_eq_take]
  exact eq_comm

theorem substr_all {s : Text} {n : ℤ} (h : s.length ≤ n) : s.substr 0 n = s := by
  rw [substr_of_nonneg le_rfl, Int.toNat_zero, List.drop_zero, List.take_of_length_le (by omega)]

/-- What is after a position. -/
theorem substr_rest {s : Text} {i : ℤ} (hi : 0 ≤ i) : s.substr i (s.length - i) = s.drop i.toNat := by
  rw [substr_of_nonneg hi, List.take_of_length_le]
  rw [List.length_drop]; omega

/-! ## Occurrences -/

theorem findFrom_some {t : Text} : ∀ {s : Text} {k j : ℕ}, findFrom t k s = some j →
    k ≤ j ∧ t <+: s.drop (j - k) ∧ ∀ i < j - k, ¬t <+: s.drop i
  | [], k, j, h => by
    unfold findFrom at h
    split at h
    · next ht =>
      obtain rfl := Option.some.inj h
      rw [List.isEmpty_iff.1 ht]
      exact ⟨le_rfl, List.nil_prefix, fun i hi => by omega⟩
    · simp at h
  | c :: s, k, j, h => by
    unfold findFrom at h
    split at h
    · next hp =>
      obtain rfl := Option.some.inj h
      refine ⟨le_rfl, ?_, fun i hi => by omega⟩
      rw [Nat.sub_self, List.drop_zero]
      exact List.isPrefixOf_iff_prefix.1 hp
    · next hp =>
      obtain ⟨hk, hj, hfirst⟩ := findFrom_some h
      refine ⟨by omega, ?_, fun i hi => ?_⟩
      · rw [show j - k = (j - (k + 1)) + 1 by omega, List.drop_succ_cons]
        exact hj
      · cases i with
        | zero => rw [List.drop_zero, ← List.isPrefixOf_iff_prefix]; exact hp
        | succ i => rw [List.drop_succ_cons]; exact hfirst i (by omega)

theorem findFrom_none {t : Text} : ∀ {s : Text} {k : ℕ}, findFrom t k s = none →
    ∀ i ≤ s.length, ¬t <+: s.drop i
  | [], k, h, i, hi => by
    unfold findFrom at h
    split at h
    · simp at h
    · next ht =>
      rw [List.drop_nil, List.prefix_nil]
      exact fun h => ht (by rw [h]; rfl)
  | c :: s, k, h, i, hi => by
    unfold findFrom at h
    split at h
    · simp at h
    · next hp =>
      cases i with
      | zero => rw [List.drop_zero, ← List.isPrefixOf_iff_prefix]; exact hp
      | succ i => rw [List.drop_succ_cons]; exact findFrom_none h i (by simpa using hi)

theorem indexOf_cases (s t : Text) (i : ℤ) :
    (s.indexOf t i = -1 ∧ ∀ j : ℕ, 0 ≤ i → i ≤ j → j ≤ s.length → ¬t <+: s.drop j) ∨
    ∃ k : ℕ, s.indexOf t i = k ∧ 0 ≤ i ∧ i ≤ k ∧ t <+: s.drop k ∧
      ∀ j : ℕ, i ≤ j → j < k → ¬t <+: s.drop j := by
  unfold indexOf
  split
  · next h => exact .inl ⟨rfl, fun j h0 hj hs => by omega⟩
  · next h =>
    split
    · next k hk =>
      obtain ⟨hle, hat, hfirst⟩ := findFrom_some hk
      rw [List.drop_drop, show i.toNat + (k - i.toNat) = k by omega] at hat
      refine .inr ⟨k, rfl, by omega, by omega, hat, fun j hj hlt => ?_⟩
      have := hfirst (j - i.toNat) (by omega)
      rwa [List.drop_drop, show i.toNat + (j - i.toNat) = j by omega] at this
    · next hk =>
      refine .inl ⟨rfl, fun j h0 hj hs => ?_⟩
      have := findFrom_none hk (j - i.toNat) (by rw [List.length_drop]; omega)
      rwa [List.drop_drop, show i.toNat + (j - i.toNat) = j by omega] at this

/-- The end of an occurrence is in the string, or there is nothing to look for. -/
theorem length_le_of_prefix {s t : Text} {k : ℕ} (h : t <+: s.drop k) :
    t = [] ∨ k + t.length ≤ s.length := by
  have := h.length_le
  rw [List.length_drop] at this
  rcases t with _ | ⟨c, t⟩
  · exact .inl rfl
  · rw [List.length_cons] at this ⊢; exact .inr (by omega)

theorem indexOf_neg (s t : Text) (i : ℤ) : -1 ≤ s.indexOf t i := by
  rcases indexOf_cases s t i with ⟨h, _⟩ | ⟨k, h, _⟩ <;> omega

/-- The index of an occurrence. -/
theorem indexOf_found {s t : Text} {i : ℤ} (h : 0 ≤ s.indexOf t i) :
    0 ≤ i ∧ i ≤ s.indexOf t i ∧ s.indexOf t i + t.length ≤ s.length ∧
      s.substr (s.indexOf t i) t.length = t := by
  rcases indexOf_cases s t i with ⟨h', _⟩ | ⟨k, h', h0, hi, hat, _⟩
  · omega
  · have hk : k + t.length ≤ s.length := by
      rcases length_le_of_prefix hat with rfl | hk
      · -- An empty string is found where the search starts, which is in the string.
        rw [h'] at h
        unfold indexOf at h'
        split at h'
        · omega
        · next hs =>
          have : findFrom ([] : Text) i.toNat (s.drop i.toNat) = some i.toNat := by
            cases s.drop i.toNat <;> simp [findFrom]
          rw [this] at h'
          simp only [Nat.cast_inj] at h'
          simp only [List.length_nil]
          omega
      · exact hk
    rw [h']
    exact ⟨h0, hi, by omega, substr_eq_iff.2 hat⟩

/-- An occurrence is not before the index. -/
theorem indexOf_first {s t : Text} {i j : ℤ} (hi : 0 ≤ i) (hj : i ≤ j) (hs : j + t.length ≤ s.length)
    (h : s.substr j t.length = t) : 0 ≤ s.indexOf t i ∧ s.indexOf t i ≤ j := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (hi.trans hj)
  have hat := substr_eq_iff.1 h
  rcases indexOf_cases s t i with ⟨_, hno⟩ | ⟨k, hk, h0, hik, _, hfirst⟩
  · exact absurd hat (hno j hi hj (by omega))
  · rw [hk]
    refine ⟨by omega, ?_⟩
    by_contra! hlt
    exact hfirst j hj (by omega) hat

theorem replace_of_neg {s t u : Text} (h : s.indexOf t 0 < 0) : s.replace t u = s := by
  have : findFrom t 0 s = none := by
    by_contra hne
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hne
    simp only [indexOf, Int.toNat_zero, List.drop_zero, hk] at h
    split at h <;> omega
  rw [replace, this]

/-- The first occurrence from the start. -/
theorem findFrom_of_indexOf {s t : Text} (h : 0 ≤ s.indexOf t 0) :
    findFrom t 0 s = some (s.indexOf t 0).toNat := by
  unfold indexOf at h ⊢
  split at h
  · omega
  · next hs =>
    rw [ite_eq_right hs]
    simp only [Int.toNat_zero, List.drop_zero] at h ⊢
    split at h
    · next k hk => simp [hk]
    · omega

theorem substr_before {s : Text} {k : ℤ} : s.substr 0 k = s.take k.toNat := by
  rw [substr_of_nonneg le_rfl, Int.toNat_zero, List.drop_zero]

theorem replace_of_nonneg {s t u : Text} (h : 0 ≤ s.indexOf t 0) :
    s.replace t u = s.substr 0 (s.indexOf t 0) ++ (u ++ s.substr (s.indexOf t 0 + t.length)
      (s.length - (s.indexOf t 0 + t.length))) := by
  rw [replace, findFrom_of_indexOf h, substr_before, substr_rest (by omega)]
  dsimp only
  rw [List.append_assoc, show (s.indexOf t 0 + t.length).toNat = (s.indexOf t 0).toNat + t.length by omega]

theorem replaceFrom_skip (t u : Text) : ∀ (k : ℕ) (s : Text),
    replaceFrom t u k s = replaceFrom t u 0 (s.drop k)
  | 0, _ => by rw [List.drop_zero]
  | k + 1, [] => by simp [replaceFrom]
  | k + 1, c :: s => by rw [replaceFrom, List.drop_succ_cons]; exact replaceFrom_skip t u k s

theorem replaceFrom_none {t u : Text} : ∀ {s : Text} (k : ℕ), findFrom t k s = none →
    replaceFrom t u 0 s = s
  | [], _, _ => by simp [replaceFrom]
  | c :: s, k, h => by
    unfold findFrom at h
    split at h
    · simp at h
    · next hp =>
      rw [replaceFrom]
      simp only [hp, Bool.false_eq_true, ite_false]
      rw [replaceFrom_none (k + 1) h]

theorem replaceFrom_some {t u : Text} (ht : t ≠ []) : ∀ {s : Text} {k j : ℕ},
    findFrom t k s = some j → replaceFrom t u 0 s =
      s.take (j - k) ++ (u ++ replaceFrom t u 0 (s.drop (j - k + t.length)))
  | [], k, j, h => by
    unfold findFrom at h
    split at h
    · next h' => exact absurd (List.isEmpty_iff.1 h') ht
    · simp at h
  | c :: s, k, j, h => by
    have hlen : 0 < t.length := List.length_pos_iff.2 ht
    unfold findFrom at h
    split at h
    · next hp =>
      obtain rfl := Option.some.inj h
      rw [replaceFrom]
      simp only [hp, ite_true]
      rw [replaceFrom_skip, Nat.sub_self, List.take_zero, List.nil_append, Nat.zero_add]
      conv_rhs => rw [show t.length = (t.length - 1) + 1 by omega, List.drop_succ_cons]
    · next hp =>
      have hk := (findFrom_some h).1
      rw [replaceFrom]
      simp only [hp, Bool.false_eq_true, ite_false]
      rw [replaceFrom_some ht h, show j - k = (j - (k + 1)) + 1 by omega, List.take_succ_cons,
        List.cons_append, show j - (k + 1) + 1 + t.length = (j - (k + 1) + t.length) + 1 by omega,
        List.drop_succ_cons]

theorem replaceAll_of_empty {s u : Text} : s.replaceAll [] u = s := rfl

theorem replaceAll_of_neg {s t u : Text} (h : s.indexOf t 0 < 0) : s.replaceAll t u = s := by
  have : findFrom t 0 s = none := by
    by_contra hne
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hne
    simp only [indexOf, Int.toNat_zero, List.drop_zero, hk] at h
    split at h <;> omega
  unfold replaceAll
  split
  · rfl
  · exact replaceFrom_none 0 this

theorem replaceAll_of_nonneg {s t u : Text} (ht : t ≠ []) (h : 0 ≤ s.indexOf t 0) :
    s.replaceAll t u = s.substr 0 (s.indexOf t 0) ++ (u ++
      (s.substr (s.indexOf t 0 + t.length) (s.length - (s.indexOf t 0 + t.length))).replaceAll t u) := by
  have hempty : t.isEmpty = false := by simpa using ht
  rw [replaceAll, replaceAll, hempty, substr_before, substr_rest (by omega)]
  simp only [Bool.false_eq_true, ite_false]
  rw [replaceFrom_some ht (findFrom_of_indexOf h), Nat.sub_zero,
    show (s.indexOf t 0 + t.length).toNat = (s.indexOf t 0).toNat + t.length by omega]

/-! ## Codes -/

theorem toCode_cases {s : Text} (h : s.valid = true) :
    (s.length = 1 ∧ 0 ≤ s.toCode ∧ s.toCode ≤ maxChar ∧ s = [s.toCode.toNat]) ∨
      s.length ≠ 1 ∧ s.toCode = -1 := by
  match s with
  | [] => exact .inr ⟨by simp, rfl⟩
  | _ :: _ :: _ => exact .inr ⟨by simp, rfl⟩
  | [c] =>
    have : c ≤ maxChar := by simpa [valid] using h
    have h' : toCode [c] = c := ite_eq_left this
    rw [h']
    exact .inl ⟨rfl, Int.natCast_nonneg c, by exact_mod_cast this, rfl⟩

theorem ofCode_cases (n : ℤ) : (0 ≤ n ∧ n ≤ maxChar ∧ (ofCode n).length = 1 ∧ (ofCode n).toCode = n) ∨
    (n < 0 ∨ maxChar < n) ∧ (ofCode n).length = 0 := by
  unfold ofCode
  by_cases h : 0 ≤ n ∧ n ≤ maxChar
  · refine .inl ⟨h.1, h.2, by simp [h], ?_⟩
    have : n.toNat ≤ maxChar := by omega
    simp only [h, and_self, ite_true, toCode, this]
    omega
  · refine .inr ⟨by omega, ?_⟩
    rw [ite_eq_right h, List.length_nil]

theorem ofCode_toCode {s : Text} (hs : s.valid = true) (h : 0 ≤ s.toCode) : ofCode s.toCode = s := by
  rcases toCode_cases hs with ⟨_, h0, h1, h2⟩ | ⟨_, h1⟩
  · rw [ofCode, ite_eq_left ⟨h0, h1⟩, ← h2]
  · omega

/-! ## Numbers -/

/-- The number that digits stand for. -/
def number (s : Text) : ℕ := s.foldl (fun n c => 10 * n + (c - 48)) 0

theorem number_snoc (s : Text) (c : ℕ) : number (s ++ [c]) = 10 * number s + (c - 48) := by
  simp [number, List.foldl_append]

theorem number_lt {s : Text} (h : s.all isDigit = true) : number s < 10 ^ s.length := by
  induction s using List.reverseRecOn with
  | nil => simp [number]
  | append_singleton s c ih =>
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      isDigit, decide_eq_true_eq] at h
    have := ih h.1
    rw [number_snoc, List.length_append, List.length_singleton, pow_succ]
    omega

/-- Whether a string is made of digits. -/
def IsDigits (s : Text) : Prop := s ≠ [] ∧ s.all isDigit = true

theorem toInt_cases (s : Text) : (s.IsDigits ∧ s.toInt = s.number) ∨ ¬s.IsDigits ∧ s.toInt = -1 := by
  unfold toInt IsDigits
  by_cases h : s = []
  · exact .inr ⟨fun h' => h'.1 h, by simp [h]⟩
  · by_cases h' : s.all isDigit = true
    · exact .inl ⟨⟨h, h'⟩, by simp [h, h', number]⟩
    · exact .inr ⟨fun h => h' h.2, by simp [h']⟩

theorem toInt_nonneg {s : Text} : 0 ≤ s.toInt ↔ s.IsDigits := by
  rcases toInt_cases s with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']

theorem toInt_lt {s : Text} : s.toInt < 10 ^ s.length := by
  rcases toInt_cases s with ⟨h, h'⟩ | ⟨_, h'⟩
  · rw [h']; exact_mod_cast number_lt h.2
  · rw [h']; have : (0 : ℤ) < 10 ^ s.length := by positivity
    omega

/-- The digits of a number. -/
theorem ofInt_natCast (m : ℕ) : ofInt m = (Nat.toDigits 10 m).map Char.toNat := by
  rw [ofInt, ite_eq_right (by omega), ofString, show toString (m : ℤ) = m.repr from rfl, Nat.toList_repr]

theorem isDigits_ofInt (m : ℕ) : (ofInt m).IsDigits := by
  rw [ofInt_natCast]
  refine ⟨by simp [Nat.toDigits_ne_nil], List.all_eq_true.2 fun c hc => ?_⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  have hdigit := Nat.isDigit_of_mem_toDigits (by omega) (by omega) hd
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hdigit
  have h1 := hdigit.1
  have h2 := hdigit.2
  rw [ge_iff_le, UInt32.le_iff_toNat_le] at h1
  rw [UInt32.le_iff_toNat_le] at h2
  change 48 ≤ d.val.toNat at h1
  change d.val.toNat ≤ 57 at h2
  exact Bool.and_eq_true_iff.2 ⟨decide_eq_true h1, decide_eq_true h2⟩

theorem toInt_ofInt {n : ℤ} (h : 0 ≤ n) : (ofInt n).toInt = n := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rcases toInt_cases (ofInt m) with ⟨_, h'⟩ | ⟨h', _⟩
  · rw [h', ofInt_natCast, number, List.foldl_map]
    exact_mod_cast Nat.ofDigitChars_ten_toDigits (n := m)
  · exact absurd (isDigits_ofInt m) h'

theorem length_ofInt_le {n : ℤ} {k : ℕ} (hk : 0 < k) (h : n < 10 ^ k) : (ofInt n).length ≤ k := by
  by_cases h0 : n < 0
  · rw [ofInt, ite_eq_left h0]; exact Nat.zero_le _
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h0)
    rw [ofInt_natCast, List.length_map]
    exact (Nat.length_toDigits_le_iff (by omega) hk).2 (by exact_mod_cast h)

theorem length_ofInt_pos {n : ℤ} (h : 0 ≤ n) : 0 < (ofInt n).length := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact List.length_pos_iff.2 (isDigits_ofInt m).1

/-- The first digit is only `0` if there is no other one. -/
theorem ofInt_head (m : ℕ) : ofInt m = [48] ∨ ∃ c s, ofInt m = c :: s ∧ 49 ≤ c := by
  have key : ∀ m : ℕ, 0 < m → ∃ c s, (Nat.toDigits 10 m).map Char.toNat = c :: s ∧ 49 ≤ c := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases hlt : m < 10
      · rw [Nat.toDigits_of_lt_base hlt]
        exact ⟨_, _, rfl, (by decide : ∀ m < 10, 0 < m → 49 ≤ (Nat.digitChar m).toNat) m hlt hm⟩
      · obtain ⟨c, s, h, hc⟩ := ih (m / 10) (by omega) (by omega)
        rw [Nat.toDigits_of_base_le (by omega) (by omega), List.map_append, h]
        exact ⟨c, _, rfl, hc⟩
  rw [ofInt_natCast]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact .inl rfl
  · exact .inr (key m hm)

theorem ofInt_digit {c : ℕ} (h : isDigit c = true) : ofInt ((c - 48 : ℕ) : ℤ) = [c] := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.1
  have hd : d < 10 := by omega
  rw [ofInt_natCast, show 48 + d - 48 = d by omega, Nat.toDigits_of_lt_base hd]
  exact (by decide : ∀ d < 10, [Nat.digitChar d].map Char.toNat = [48 + d]) d hd

/-- Digits are some zeros and then the digits of the number that they stand for. -/
theorem eq_zeros_append {s : Text} (h : s.IsDigits) : ∃ k, s = List.replicate k 48 ++ ofInt (number s) := by
  induction s using List.reverseRecOn with
  | nil => exact absurd rfl h.1
  | append_singleton s c ih =>
    obtain ⟨_, hall⟩ := h
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall
    have hc := ofInt_digit hall.2
    rw [number_snoc]
    by_cases hs : s = []
    · exact ⟨0, by simp [hs, number, hc]⟩
    · obtain ⟨k, hk⟩ := ih ⟨hs, hall.1⟩
      rcases Nat.eq_zero_or_pos (number s) with h0 | h0
      · refine ⟨k + 1, ?_⟩
        rw [h0, Nat.mul_zero, Nat.zero_add, hc, List.replicate_succ']
        rw [h0] at hk
        rw [hk, show ofInt ((0 : ℕ) : ℤ) = [48] from rfl]
      · have hlt : c - 48 < 10 := by
          have := hall.2
          simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
          omega
        refine ⟨k, ?_⟩
        rw [ofInt_natCast, Nat.toDigits_of_base_le (by omega) (by omega),
          show (10 * number s + (c - 48)) / 10 = number s by omega,
          show (10 * number s + (c - 48)) % 10 = c - 48 by omega, List.map_append, ← ofInt_natCast,
          ← List.append_assoc, ← hk, ← hc, ofInt_natCast, Nat.toDigits_of_lt_base hlt]

/-- A number from that of all digits but the last one. -/
theorem toInt_snoc {s : Text} {c : ℕ} (hs : s ≠ []) :
    (0 ≤ (s ++ [c]).toInt ↔ 0 ≤ s.toInt ∧ 0 ≤ Text.toInt [c]) ∧
      (0 ≤ s.toInt → 0 ≤ Text.toInt [c] → (s ++ [c]).toInt = 10 * s.toInt + Text.toInt [c]) := by
  have hiff : (s ++ [c]).IsDigits ↔ s.IsDigits ∧ IsDigits [c] := by
    simp [IsDigits, hs]
  refine ⟨by rw [toInt_nonneg, toInt_nonneg, toInt_nonneg, hiff], fun h1 h2 => ?_⟩
  rw [toInt_nonneg] at h1 h2
  rcases toInt_cases (s ++ [c]) with ⟨_, h⟩ | ⟨h, _⟩
  · rcases toInt_cases s with ⟨_, h'⟩ | ⟨h', _⟩
    · rcases toInt_cases [c] with ⟨_, h''⟩ | ⟨h'', _⟩
      · rw [h, h', h'', number_snoc]
        simp [number]
      · exact absurd h2 h''
    · exact absurd h1 h'
  · exact absurd (hiff.2 ⟨h1, h2⟩) h

theorem toInt_single (c : ℕ) : (48 ≤ c ∧ c ≤ 57 ∧ Text.toInt [c] = c - 48) ∨
    (c < 48 ∨ 57 < c) ∧ Text.toInt [c] = -1 := by
  rcases toInt_cases [c] with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    simp only [IsDigits, ne_eq, List.cons_ne_nil, not_false_eq_true, List.all_cons, List.all_nil,
      Bool.and_true, true_and, isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  · refine .inl ⟨h.1, h.2, ?_⟩
    rw [h']
    simp only [number, List.foldl_cons, List.foldl_nil]
    omega
  · exact .inr ⟨by omega, h'⟩

end Eremos.Text
