import Eremos.Regex
import Mathlib.Computability.Language

/-!
# What regular expressions match

`Regex.language` has the strings that an expression matches. All of them consist of characters of
SMT-LIB. So the functions that simplify an expression do not change its language at all.
-/

namespace Eremos

open scoped Computability

namespace Text

theorem valid_cons {c : Nat} {s : Text} : valid (c :: s) = true ↔ c ≤ maxChar ∧ valid s = true := by
  simp [valid]

theorem valid_append {s t : Text} : valid (s ++ t) = true ↔ valid s = true ∧ valid t = true := by
  simp [valid]

end Text

namespace Regex

/-- The strings that an expression matches. -/
def language : Regex → Language ℕ
  | none => 0
  | text s => {w | w = s ∧ Text.valid w = true}
  | range lo hi => {w | ∃ c, w = [c] ∧ lo ≤ c ∧ c ≤ hi ∧ c ≤ Text.maxChar}
  | append r s => r.language * s.language
  | union r s => r.language + s.language
  | inter r s => {w | w ∈ r.language ∧ w ∈ s.language}
  | star r => r.language∗
  | comp r => {w | Text.valid w = true ∧ w ∉ r.language}
  | loop lo hi r => {w | ∃ n, lo ≤ n ∧ n ≤ hi ∧ w ∈ r.language ^ n}

theorem mem_text {s w : Text} : w ∈ (text s).language ↔ w = s ∧ Text.valid w = true := Iff.rfl

theorem mem_empty {w : Text} : w ∈ (text []).language ↔ w = [] := by
  simp only [mem_text, and_iff_left_iff_imp]
  rintro rfl
  rfl

theorem language_empty : (text []).language = 1 := by
  ext w
  rw [mem_empty, Language.mem_one]

theorem mem_range {lo hi : Nat} {w : Text} : w ∈ (range lo hi).language ↔
    ∃ c, w = [c] ∧ lo ≤ c ∧ c ≤ hi ∧ c ≤ Text.maxChar := Iff.rfl

theorem mem_append {r s : Regex} {w : Text} : w ∈ (append r s).language ↔
    ∃ u ∈ r.language, ∃ v ∈ s.language, u ++ v = w := Language.mem_mul

theorem mem_union {r s : Regex} {w : Text} : w ∈ (union r s).language ↔
    w ∈ r.language ∨ w ∈ s.language := Language.mem_add _ _ _

theorem mem_inter {r s : Regex} {w : Text} : w ∈ (inter r s).language ↔
    w ∈ r.language ∧ w ∈ s.language := Iff.rfl

theorem mem_comp {r : Regex} {w : Text} : w ∈ (comp r).language ↔
    Text.valid w = true ∧ w ∉ r.language := Iff.rfl

theorem mem_loop {lo hi : Nat} {r : Regex} {w : Text} : w ∈ (loop lo hi r).language ↔
    ∃ n, lo ≤ n ∧ n ≤ hi ∧ w ∈ r.language ^ n := Iff.rfl

theorem not_mem_none {w : Text} : w ∉ none.language := Language.notMem_zero w

theorem valid_flatten {ws : List Text} (h : ∀ w ∈ ws, Text.valid w = true) :
    Text.valid ws.flatten = true := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatten_cons, Text.valid_append]
    exact ⟨h w (by simp), ih fun w hw => h w (by simp [hw])⟩

theorem valid_of_mem : ∀ {r : Regex} {w : Text}, w ∈ r.language → Text.valid w = true
  | none, _, h => absurd h not_mem_none
  | text _, _, h => h.2
  | range _ _, _, h => by
    obtain ⟨c, rfl, _, _, h⟩ := h
    simpa [Text.valid] using h
  | append r s, _, h => by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_append.1 h
    exact Text.valid_append.2 ⟨valid_of_mem hu, valid_of_mem hv⟩
  | union r s, _, h => (mem_union.1 h).elim valid_of_mem valid_of_mem
  | inter r s, _, h => valid_of_mem h.1
  | star r, _, h => by
    obtain ⟨ws, rfl, hws⟩ := Language.mem_kstar.1 h
    exact valid_flatten fun w hw => valid_of_mem (hws w hw)
  | comp r, _, h => h.1
  | loop lo hi r, _, h => by
    obtain ⟨n, _, _, h⟩ := h
    obtain ⟨ws, rfl, _, hws⟩ := Language.mem_pow.1 h
    exact valid_flatten fun w hw => valid_of_mem (hws w hw)

theorem mem_all {w : Text} : w ∈ all.language ↔ Text.valid w = true := by
  refine ⟨valid_of_mem, fun h => Language.mem_kstar.2 ⟨w.map ([·]), ?_, ?_⟩⟩
  · induction w with
    | nil => rfl
    | cons c w ih => simpa using ih (Text.valid_cons.1 h).2
  intro u hu
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hu
  have : c ≤ Text.maxChar := by simpa using List.all_eq_true.1 h c hc
  exact ⟨c, rfl, Nat.zero_le _, this, this⟩

theorem nullable_iff : ∀ {r : Regex}, r.nullable = true ↔ [] ∈ r.language
  | none => by simp [nullable, not_mem_none]
  | text s => by
    simp only [nullable, List.isEmpty_iff, mem_text]
    exact ⟨fun h => ⟨h.symm, rfl⟩, fun h => h.1.symm⟩
  | range _ _ => by simp [nullable, mem_range]
  | append r s => by
    simp [nullable, mem_append, nullable_iff (r := r), nullable_iff (r := s)]
  | union r s => by simp [nullable, mem_union, nullable_iff (r := r), nullable_iff (r := s)]
  | inter r s => by simp [nullable, mem_inter, nullable_iff (r := r), nullable_iff (r := s)]
  | star r => by simp [nullable, language, Language.nil_mem_kstar]
  | comp r => by
    simp only [nullable, Bool.not_eq_true', mem_comp, ← nullable_iff (r := r), Bool.not_eq_true]
    exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | loop lo hi r => by
    simp only [nullable, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, mem_loop,
      nullable_iff (r := r)]
    constructor
    · rintro ⟨h, rfl | hr⟩
      · exact ⟨0, le_rfl, h, by simp [Language.mem_one]⟩
      · refine ⟨lo, le_rfl, h, Language.mem_pow.2 ⟨List.replicate lo [], by simp, by simp, ?_⟩⟩
        intro w hw
        rwa [List.eq_of_mem_replicate hw]
    · rintro ⟨n, h, h', hn⟩
      refine ⟨h.trans h', ?_⟩
      rcases Nat.eq_zero_or_pos lo with h0 | h0
      · exact .inl h0
      · obtain ⟨ws, hws, hlen, hall⟩ := Language.mem_pow.1 hn
        cases ws with
        | nil => simp at hlen; omega
        | cons w ws =>
          simp only [List.flatten_cons, List.nil_eq, List.append_eq_nil_iff] at hws
          exact .inr (hws.1 ▸ hall w (by simp))

/-! ## Building expressions -/

theorem mkAppend_language : ∀ (r s : Regex), (mkAppend r s).language = r.language * s.language := by
  have hall : all.language * all.language = all.language := by
    ext w
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.1 h
      exact mem_all.2 (Text.valid_append.2 ⟨mem_all.1 hu, mem_all.1 hv⟩)
    · exact Language.mem_mul.2 ⟨[], mem_all.2 rfl, w, h, rfl⟩
  intro r s
  fun_induction mkAppend r s with
  | case1 | case2 => simp [language]
  | case3 s => rw [language_empty, one_mul]
  | case4 r => rw [language_empty, mul_one]
  | case5 a b s _ _ ih => simp only [language, ih, mul_assoc]
  | case6 r t => simp only [language, ← mul_assoc, hall]
  | case7 | case9 | case10 => rfl
  | case8 => exact hall.symm

theorem mem_unionParts : ∀ {r : Regex} {w : Text},
    w ∈ r.language ↔ ∃ s ∈ r.unionParts, w ∈ s.language
  | none, w => by simp [unionParts, not_mem_none]
  | union r s, w => by
    simp only [mem_union, mem_unionParts (r := r), mem_unionParts (r := s), unionParts,
      List.mem_append, or_and_right, exists_or]
  | text _, _ | range _ _, _ | append _ _, _ | inter _ _, _ | star _, _ | comp _, _
  | loop _ _ _, _ => by simp [unionParts]

theorem mem_interParts : ∀ {r : Regex} {w : Text}, Text.valid w = true →
    (w ∈ r.language ↔ ∀ s ∈ r.interParts, w ∈ s.language)
  | inter r s, w, h => by
    simp only [mem_inter, mem_interParts (r := r) h, mem_interParts (r := s) h, interParts,
      List.mem_append, or_imp, forall_and]
  | none, _, h | text _, _, h | range _ _, _, h | append _ _, _, h | union _ _, _, h | star _, _, h
  | comp _, _, h | loop _ _ _, _, h => by
    simp only [interParts]
    split
    · next hr => simp [hr, mem_all, h]
    · simp

theorem mem_mergeParts {s : Regex} : ∀ {as bs : List Regex},
    s ∈ mergeParts as bs ↔ s ∈ as ∨ s ∈ bs := by
  intro as bs
  fun_induction mergeParts as bs <;> simp_all <;> tauto

theorem mem_ofUnion : ∀ {rs : List Regex} {w : Text},
    w ∈ (ofUnion rs).language ↔ ∃ r ∈ rs, w ∈ r.language
  | [], w => by simp [ofUnion, not_mem_none]
  | [r], w => by simp [ofUnion]
  | r :: s :: rs, w => by
    rw [ofUnion, mem_union, mem_ofUnion]
    · simp
    · simp

theorem mem_ofInter : ∀ {rs : List Regex} {w : Text}, Text.valid w = true →
    (w ∈ (ofInter rs).language ↔ ∀ r ∈ rs, w ∈ r.language)
  | [], w, h => by simp [ofInter, mem_all, h]
  | [r], w, _ => by simp [ofInter]
  | r :: s :: rs, w, h => by
    rw [ofInter, mem_inter, mem_ofInter h]
    · simp
    · simp

theorem mkUnion_language (r s : Regex) : (mkUnion r s).language = r.language + s.language := by
  ext w
  have hparts : w ∈ r.language + s.language ↔
      ∃ t ∈ mergeParts r.unionParts s.unionParts, w ∈ t.language := by
    simp only [Language.mem_add, mem_unionParts (r := r), mem_unionParts (r := s), mem_mergeParts,
      or_and_right, exists_or]
  rw [hparts, mkUnion]
  split
  · next h =>
    obtain ⟨t, ht, hall⟩ := List.any_eq_true.1 h
    obtain rfl := of_decide_eq_true hall
    exact ⟨fun h => ⟨_, ht, h⟩, fun ⟨_, _, h⟩ => mem_all.2 (valid_of_mem h)⟩
  · dsimp only
    rw [mem_ofUnion]
    split
    · next h =>
      obtain ⟨t, ht, h⟩ := List.any_eq_true.1 h
      obtain ⟨hne, hnull⟩ := of_decide_eq_true h
      constructor
      · rintro ⟨u, hu, h⟩
        exact ⟨u, (List.mem_filter.1 hu).1, h⟩
      · rintro ⟨u, hu, h⟩
        by_cases he : u = text []
        · subst he
          rw [mem_empty.1 h]
          exact ⟨t, List.mem_filter.2 ⟨ht, by simpa using hne⟩, nullable_iff.1 hnull⟩
        · exact ⟨u, List.mem_filter.2 ⟨hu, by simpa using he⟩, h⟩
    · rfl

theorem mkInter_language (r s : Regex) : (mkInter r s).language = (inter r s).language := by
  ext w
  by_cases hw : Text.valid w = true
  · have hparts : w ∈ (inter r s).language ↔
        ∀ t ∈ mergeParts r.interParts s.interParts, w ∈ t.language := by
      simp only [mem_inter, mem_interParts (r := r) hw, mem_interParts (r := s) hw, mem_mergeParts,
        or_imp, forall_and]
    rw [hparts, mkInter]
    split
    · next h =>
      obtain ⟨t, ht, hnone⟩ := List.any_eq_true.1 h
      obtain rfl := of_decide_eq_true hnone
      exact ⟨fun h => absurd h not_mem_none, fun h => h _ ht⟩
    · exact mem_ofInter hw
  · exact ⟨fun h => absurd (valid_of_mem h) hw, fun h => absurd (valid_of_mem h) hw⟩

theorem mkStar_language (r : Regex) : (mkStar r).language = r.language∗ := by
  unfold mkStar
  split
  · rw [language_empty, language, kstar_zero]
  · rw [language_empty, kstar_one]
  · simp [language]
  · rfl

theorem mkComp_language (r : Regex) : (mkComp r).language = (comp r).language := by
  ext w
  unfold mkComp
  split
  · simp [mem_all, mem_comp, not_mem_none]
  · next r =>
    simp only [mem_comp, not_and, not_not]
    exact ⟨fun h => ⟨valid_of_mem h, fun _ => h⟩, fun h => h.2 h.1⟩
  · split
    · next h => simp [h, mem_comp, mem_all, not_mem_none]
    · rfl

theorem mkLoop_language (lo hi : Nat) (r : Regex) :
    (mkLoop lo hi r).language = (loop lo hi r).language := by
  ext w
  unfold mkLoop
  split
  · next h =>
    refine ⟨fun h => absurd h not_mem_none, fun ⟨n, h1, h2, _⟩ => by omega⟩
  split
  · next h0 =>
    subst h0
    rw [mem_empty, mem_loop]
    constructor
    · rintro rfl
      exact ⟨0, by omega, le_rfl, by simp [Language.mem_one]⟩
    · rintro ⟨n, _, h2, h⟩
      obtain rfl : n = 0 := by omega
      simpa [Language.mem_one] using h
  split
  · next h1 =>
    obtain ⟨rfl, rfl⟩ := h1
    constructor
    · exact fun h => ⟨1, le_rfl, le_rfl, by simpa using h⟩
    · rintro ⟨n, h1, h2, h⟩
      obtain rfl : n = 1 := by omega
      simpa using h
  split
  · have hpow : ∀ n, w ∈ (none.language : Language ℕ) ^ n ↔ n = 0 ∧ w = [] := by
      intro n
      cases n with
      | zero => simp [Language.mem_one]
      | succ n => simp [language, Language.notMem_zero]
    simp only [mem_loop, hpow]
    split
    · next h0 =>
      subst h0
      rw [mem_empty]
      exact ⟨fun h => ⟨0, le_rfl, by omega, rfl, h⟩, fun ⟨_, _, _, _, h⟩ => h⟩
    · next h0 =>
      exact ⟨fun h => absurd h not_mem_none, fun ⟨n, h1, _, h2, _⟩ => by omega⟩
  · simp only [mem_loop, language_empty, one_pow, Language.mem_one]
    exact ⟨fun h => ⟨lo, le_rfl, by omega, h⟩, fun ⟨_, _, _, h⟩ => h⟩
  · rfl

theorem simplify_language : ∀ r : Regex, r.simplify.language = r.language
  | none | text _ => rfl
  | range lo hi => by
    unfold simplify
    split
    · rfl
    · ext w
      exact ⟨fun h => absurd h not_mem_none, fun ⟨c, _, h1, h2, _⟩ => by omega⟩
  | append r s => by rw [simplify, mkAppend_language, simplify_language r, simplify_language s, language]
  | union r s => by rw [simplify, mkUnion_language, simplify_language r, simplify_language s, language]
  | inter r s => by rw [simplify, mkInter_language, language, simplify_language r, simplify_language s, language]
  | star r => by rw [simplify, mkStar_language, simplify_language r, language]
  | comp r => by rw [simplify, mkComp_language, language, simplify_language r, language]
  | loop lo hi r => by rw [simplify, mkLoop_language, language, simplify_language r, language]

/-! ## Derivatives -/

theorem cons_mem_mul {α : Type*} {L M : Language α} {c : α} {w : List α} : c :: w ∈ L * M ↔
    (∃ u v, c :: u ∈ L ∧ v ∈ M ∧ u ++ v = w) ∨ ([] ∈ L ∧ c :: w ∈ M) := by
  rw [Language.mem_mul]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    cases u with
    | nil => exact .inr ⟨hu, by simpa using h ▸ hv⟩
    | cons d u =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact .inl ⟨u, v, hu, hv, h⟩
  · rintro (⟨u, v, hu, hv, rfl⟩ | ⟨h, hw⟩)
    · exact ⟨c :: u, hu, v, hv, rfl⟩
    · exact ⟨[], h, _, hw, rfl⟩

/-- A string of `n` parts that starts with `c` is a part that does, and `n - 1` others. -/
theorem cons_mem_pow {α : Type*} {L : Language α} {c : α} {w : List α} : ∀ {n : ℕ}, c :: w ∈ L ^ n ↔
    0 < n ∧ ∃ u v, c :: u ∈ L ∧ v ∈ L ^ (n - 1) ∧ u ++ v = w
  | 0 => by simp [Language.mem_one]
  | n + 1 => by
    rw [pow_succ', cons_mem_mul, cons_mem_pow (n := n)]
    simp only [Nat.succ_pos, true_and, Nat.add_sub_cancel]
    constructor
    · rintro (h | ⟨h, hn, u, v, hu, hv, huv⟩)
      · exact h
      · refine ⟨u, v, hu, ?_, huv⟩
        have : v ∈ L * L ^ (n - 1) := Language.mem_mul.2 ⟨[], h, v, hv, rfl⟩
        rwa [← pow_succ', Nat.sub_add_cancel hn] at this
    · exact .inl

theorem cons_mem_star {α : Type*} {L : Language α} {c : α} {w : List α} : c :: w ∈ L∗ ↔
    ∃ u v, c :: u ∈ L ∧ v ∈ L∗ ∧ u ++ v = w := by
  simp only [Language.kstar_eq_iSup_pow, Language.mem_iSup, cons_mem_pow]
  constructor
  · rintro ⟨n, _, u, v, hu, hv, h⟩
    exact ⟨u, v, hu, ⟨_, hv⟩, h⟩
  · rintro ⟨u, v, hu, ⟨n, hv⟩, h⟩
    exact ⟨n + 1, Nat.succ_pos _, u, v, hu, hv, h⟩

theorem mem_deriv {c : ℕ} (hc : c ≤ Text.maxChar) : ∀ {r : Regex} {w : Text},
    w ∈ (r.deriv c).language ↔ c :: w ∈ r.language
  | none, w => by simp [deriv, not_mem_none]
  | text [], w => by simp [deriv, not_mem_none, mem_text]
  | text (d :: s), w => by
    simp only [deriv]
    split
    · next h => simp [mem_text, Text.valid_cons, h ▸ hc, h]
    · next h => simp [mem_text, not_mem_none, h]
  | range lo hi, w => by
    simp only [deriv]
    split
    · next h =>
      rw [mem_empty, mem_range]
      constructor
      · rintro rfl
        exact ⟨c, rfl, h.1, h.2, hc⟩
      · rintro ⟨d, h, _⟩
        simpa using (List.cons.inj h).2
    · next h =>
      refine ⟨fun h => absurd h not_mem_none, ?_⟩
      rintro ⟨d, hd, h1, h2, _⟩
      obtain ⟨rfl, _⟩ := List.cons.inj hd
      exact absurd ⟨h1, h2⟩ h
  | append r s, w => by
    rw [deriv, mkUnion_language, mkAppend_language, Language.mem_add, Language.mem_mul, language,
      cons_mem_mul]
    refine or_congr ?_ ?_
    · simp only [mem_deriv hc (r := r)]
      exact ⟨fun ⟨u, hu, v, hv, h⟩ => ⟨u, v, hu, hv, h⟩, fun ⟨u, v, hu, hv, h⟩ => ⟨u, hu, v, hv, h⟩⟩
    · rw [← nullable_iff]
      split
      · next h => simp [h, mem_deriv hc (r := s)]
      · next h => simp [h, not_mem_none]
  | union r s, w => by
    rw [deriv, mkUnion_language, Language.mem_add, mem_union, mem_deriv hc, mem_deriv hc]
  | inter r s, w => by
    rw [deriv, mkInter_language, mem_inter, mem_inter, mem_deriv hc, mem_deriv hc]
  | star r, w => by
    rw [deriv, mkAppend_language, Language.mem_mul, language, cons_mem_star]
    simp only [mem_deriv hc (r := r)]
    exact ⟨fun ⟨u, hu, v, hv, h⟩ => ⟨u, v, hu, hv, h⟩, fun ⟨u, v, hu, hv, h⟩ => ⟨u, hu, v, hv, h⟩⟩
  | comp r, w => by
    rw [deriv, mkComp_language, mem_comp, mem_comp, mem_deriv hc, Text.valid_cons]
    simp [hc]
  | loop lo hi r, w => by
    simp only [mem_loop, cons_mem_pow, deriv]
    split
    · next h => exact ⟨fun h => absurd h not_mem_none, fun ⟨n, h1, h2, h3, _⟩ => by omega⟩
    · next h =>
      rw [mkAppend_language, Language.mem_mul, mkLoop_language]
      simp only [mem_deriv hc (r := r), mem_loop]
      constructor
      · rintro ⟨u, hu, v, ⟨n, h1, h2, hv⟩, huv⟩
        exact ⟨n + 1, by omega, by omega, Nat.succ_pos _, u, v, hu, hv, huv⟩
      · rintro ⟨n, h1, h2, h3, u, v, hu, hv, huv⟩
        exact ⟨u, hu, v, ⟨n - 1, by omega, by omega, hv⟩, huv⟩

theorem accepts_iff : ∀ {s : Text} {r : Regex}, Text.valid s = true →
    (r.accepts s = true ↔ s ∈ r.language)
  | [], r, _ => nullable_iff
  | c :: s, r, h => by
    rw [Text.valid_cons] at h
    rw [accepts, accepts_iff h.2, mem_deriv h.1]

/-! ### Matching part by part -/

theorem mem_of_shortest : ∀ {s : Text} {r : Regex} {n : Nat}, Text.valid s = true →
    r.shortest s = some n → s.take n ∈ r.language
  | [], r, n, _, h => by
    rw [shortest] at h
    split at h
    · next hr => rw [List.take_nil]; exact nullable_iff.1 hr
    · simp at h
  | c :: s, r, n, hs, h => by
    rw [Text.valid_cons] at hs
    rw [shortest] at h
    split at h
    · next hr =>
      obtain rfl := Option.some.inj h
      exact nullable_iff.1 hr
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (mem_deriv hs.1).1 (mem_of_shortest hs.2 hm)

/-- What `first` returns: a string that is matched, and the rest. -/
def Splits (s : Text) (L : Language Nat) (x : Nat × Text) : Prop :=
  ∃ u ∈ L, s = u ++ x.2

theorem takeMany_spec {L : Language Nat} {first : Text → Option (Nat × Text)}
    (h : ∀ s x, Text.valid s = true → first s = some x → Splits s L x) :
    ∀ (k n : Nat) (s : Text) (x : Nat × Text), Text.valid s = true →
      takeMany first k n s = some x → Splits s (L ^ k) x
  | 0, n, s, x, _, hx => by
    obtain rfl := Option.some.inj hx
    exact ⟨[], (Language.mem_one _).2 rfl, rfl⟩
  | k + 1, n, s, x, hs, hx => by
    rw [takeMany] at hx
    split at hx
    · next m rest hm =>
      obtain ⟨u, hu, rfl⟩ := h s _ hs hm
      obtain ⟨w, hw, hrest⟩ := takeMany_spec h k _ _ x (Text.valid_append.1 hs).2 hx
      refine ⟨u ++ w, ?_, by rw [List.append_assoc, ← hrest]⟩
      rw [pow_succ']
      exact Language.mem_mul.2 ⟨u, hu, w, hw, rfl⟩
    · simp at hx

theorem first_spec : ∀ {r : Regex} {s : Text} {x : Nat × Text}, Text.valid s = true →
    r.first s = some x → Splits s r.language x
  | none, _, _, _, h => by simp [first] at h
  | text t, s, x, hs, h => by
    rw [first] at h
    split at h
    · next ht =>
      obtain rfl := Option.some.inj h
      obtain ⟨u, rfl⟩ := List.isPrefixOf_iff_prefix.1 ht
      exact ⟨t, mem_text.2 ⟨rfl, (Text.valid_append.1 hs).1⟩, by rw [List.drop_left' rfl]⟩
    · simp at h
  | range _ _, [], _, _, h => by simp [first] at h
  | range lo hi, c :: s, x, hs, h => by
    rw [first] at h
    split at h
    · next hc =>
      obtain rfl := Option.some.inj h
      exact ⟨[c], mem_range.2 ⟨c, rfl, hc.1, hc.2, (Text.valid_cons.1 hs).1⟩, rfl⟩
    · simp at h
  | append r t, s, x, hs, h => by
    rw [first] at h
    split at h
    · next n rest hr =>
      obtain ⟨⟨m, rest'⟩, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨u, hu, rfl⟩ := first_spec hs hr
      obtain ⟨w, hw, hrest⟩ := first_spec (Text.valid_append.1 hs).2 ht
      exact ⟨u ++ w, Language.mem_mul.2 ⟨u, hu, w, hw, rfl⟩, by rw [List.append_assoc, ← hrest]⟩
    · simp at h
  | union r t, s, x, hs, h => by
    have left {y} (hy : r.first s = some y) : Splits s (union r t).language y :=
      (first_spec hs hy).imp fun _ hu => ⟨mem_union.2 (.inl hu.1), hu.2⟩
    have right {y} (hy : t.first s = some y) : Splits s (union r t).language y :=
      (first_spec hs hy).imp fun _ hu => ⟨mem_union.2 (.inr hu.1), hu.2⟩
    rw [first] at h
    split at h
    · next hr ht =>
      split at h <;> obtain rfl := Option.some.inj h
      exacts [left hr, right ht]
    · next hr _ => obtain rfl := Option.some.inj h; exact left hr
    · next _ ht => obtain rfl := Option.some.inj h; exact right ht
    · simp at h
  | star r, s, x, _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨[], Language.nil_mem_kstar _, rfl⟩
  | loop lo hi r, s, x, hs, h => by
    rw [first] at h
    split at h
    · next hle =>
      obtain ⟨u, hu, h⟩ := takeMany_spec (fun s x hs h => first_spec hs h) lo 0 s x hs h
      exact ⟨u, mem_loop.2 ⟨lo, le_rfl, hle, hu⟩, h⟩
    · simp at h
  | inter r t, s, x, hs, h => by
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, mem_of_shortest hs hn, (List.take_append_drop _ _).symm⟩
  | comp r, s, x, hs, h => by
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, mem_of_shortest hs hn, (List.take_append_drop _ _).symm⟩

theorem fits_eq {r : Regex} {s : Text} (hs : Text.valid s = true) : r.fits s = r.accepts s := by
  rw [fits]
  split
  · next h =>
    obtain ⟨u, hu, h⟩ := first_spec hs h
    rw [List.append_nil] at h
    rw [Bool.true_or, ((accepts_iff hs).2 (h ▸ hu))]
  · rw [Bool.false_or]

/-! ### All characters at once -/

namespace Cases

theorem find_cons {c h : Nat} {r : Regex} : ∀ {cs : Cases},
    (cons h r cs).find c = if c ≤ h then r else cs.find c
  | [] => by simp [cons, find]
  | (k, s) :: rest => by
    simp only [cons]
    split
    · next hk =>
      obtain ⟨rfl, hk⟩ := hk
      simp only [find]
      split <;> split <;> first | rfl | omega
    · rfl

/-- The last character that a list has a case for. -/
def Reaches (n : Nat) : Cases → Prop
  | [] => False
  | (h, _) :: rest => n ≤ h ∨ Reaches n rest

theorem reaches_cons {n h : Nat} {r : Regex} : ∀ {cs : Cases},
    Reaches n (cons h r cs) ↔ n ≤ h ∨ Reaches n cs
  | [] => by simp [cons, Reaches]
  | (k, s) :: rest => by
    simp only [cons]
    split
    · next hk =>
      simp only [Reaches]
      constructor
      · tauto
      · rintro (h' | h' | h')
        · exact .inl (h'.trans hk.2)
        · exact .inl h'
        · exact .inr h'
    · rfl

theorem reaches_map {n : Nat} {f : Regex → Regex} : ∀ {cs : Cases}, Reaches n cs → Reaches n (cs.map f)
  | (_, _) :: _, h => by
    rw [map, reaches_cons]
    exact h.imp id reaches_map

theorem find_map {f : Regex → Regex} {c : Nat} : ∀ {cs : Cases}, Reaches c cs →
    (cs.map f).find c = f (cs.find c)
  | (h, r) :: rest, hc => by
    rw [map, find_cons]
    simp only [find]
    split
    · rfl
    · next hn => exact find_map (hc.resolve_left hn)

theorem zip_spec {f : Regex → Regex → Regex} {c : Nat} {as bs : Cases} (ha : Reaches c as)
    (hb : Reaches c bs) :
    Reaches c (as.zip f bs) ∧ (as.zip f bs).find c = f (as.find c) (bs.find c) := by
  fun_induction zip f as bs with
  | case1 => exact ha.elim
  | case2 => exact hb.elim
  | case3 h r as k s bs hlt ih =>
    rw [reaches_cons, find_cons]
    by_cases hc : c ≤ h
    · simp [find, hc, hc.trans hlt.le]
    · have := ih (ha.resolve_left hc) hb
      simp only [hc, this, find, ite_false, false_or, true_and]
  | case4 h r as k s bs _ hlt ih =>
    rw [reaches_cons, find_cons]
    by_cases hc : c ≤ k
    · simp [find, hc, hc.trans hlt.le]
    · have := ih ha (hb.resolve_left hc)
      simp only [hc, this, find, ite_false, false_or, true_and]
  | case5 h r as k s bs h1 h2 ih =>
    obtain rfl : h = k := by omega
    rw [reaches_cons, find_cons]
    by_cases hc : c ≤ h
    · simp [find, hc]
    · have := ih (ha.resolve_left hc) (hb.resolve_left hc)
      simp only [hc, this, find, ite_false, false_or, true_and]

theorem const_spec {c : Nat} (hc : c ≤ Text.maxChar) (r : Regex) :
    Reaches c (const r) ∧ (const r).find c = r := by
  simp [const, Reaches, find, hc]

theorem between_spec {c lo hi : Nat} (hc : c ≤ Text.maxChar) (r : Regex) :
    Reaches c (between lo hi r) ∧
      (between lo hi r).find c = if lo ≤ c ∧ c ≤ hi then r else .none := by
  unfold between
  split
  · refine ⟨(const_spec hc _).1, ?_⟩
    rw [(const_spec hc _).2]
    split
    · omega
    · rfl
  · dsimp only
    split <;> split <;> simp only [Reaches, find, hc, or_true, true_or, true_and, ite_true] <;>
      (repeat' split) <;> first | rfl | omega

end Cases

theorem derive_spec {c : ℕ} (hc : c ≤ Text.maxChar) : ∀ r : Regex,
    Cases.Reaches c r.derive ∧ r.derive.find c = r.deriv c
  | none | text [] => Cases.const_spec hc _
  | text (d :: s) => by
    refine ⟨(Cases.between_spec hc _).1, ?_⟩
    rw [derive, (Cases.between_spec hc _).2, deriv]
    refine if_congr ?_ rfl rfl
    omega
  | range lo hi => Cases.between_spec hc _
  | append r s => by
    have hr := derive_spec hc r
    have hs := derive_spec hc s
    have hmap := Cases.reaches_map (f := (mkAppend · s)) hr.1
    simp only [derive, deriv]
    split
    · have := Cases.zip_spec (f := mkUnion) hmap hs.1
      exact ⟨this.1, by rw [this.2, Cases.find_map hr.1, hr.2, hs.2]⟩
    · exact ⟨Cases.reaches_map hmap, by rw [Cases.find_map hmap, Cases.find_map hr.1, hr.2]⟩
  | union r s => by
    have hr := derive_spec hc r
    have hs := derive_spec hc s
    have := Cases.zip_spec (f := mkUnion) hr.1 hs.1
    exact ⟨this.1, by rw [derive, this.2, hr.2, hs.2, deriv]⟩
  | inter r s => by
    have hr := derive_spec hc r
    have hs := derive_spec hc s
    have := Cases.zip_spec (f := mkInter) hr.1 hs.1
    exact ⟨this.1, by rw [derive, this.2, hr.2, hs.2, deriv]⟩
  | star r => by
    have hr := derive_spec hc r
    exact ⟨Cases.reaches_map hr.1, by rw [derive, Cases.find_map hr.1, hr.2, deriv]⟩
  | comp r => by
    have hr := derive_spec hc r
    exact ⟨Cases.reaches_map hr.1, by rw [derive, Cases.find_map hr.1, hr.2, deriv]⟩
  | loop lo hi r => by
    have hr := derive_spec hc r
    simp only [derive, deriv]
    split
    · exact Cases.const_spec hc _
    · exact ⟨Cases.reaches_map hr.1, by rw [Cases.find_map hr.1, hr.2]⟩

/-! ## Showing that nothing matches -/

theorem Cases.exists_of_find {c : ℕ} : ∀ {cs : Cases}, Cases.Reaches c cs →
    ∃ h, (h, cs.find c) ∈ cs
  | (h, r) :: rest, hc => by
    simp only [Cases.find]
    split
    · exact ⟨h, by simp⟩
    · next hn =>
      obtain ⟨k, hk⟩ := Cases.exists_of_find (hc.resolve_left hn)
      exact ⟨k, by simp [hk]⟩

theorem mem_successors {rs : List Regex} {r : Regex} (hr : r ∈ rs) {c : ℕ} (hc : c ≤ Text.maxChar)
    {t : Regex} (ht : t ∈ (r.deriv c).unionParts) : t ∈ successors rs := by
  have inner : ∀ (cs : Cases) (found : Std.HashSet Regex) (t : Regex),
      (t ∈ found ∨ ∃ h s, (h, s) ∈ cs ∧ t ∈ s.unionParts) →
        t ∈ cs.foldl (init := found) fun found (_, s) => found.insertMany s.unionParts := by
    intro cs
    induction cs with
    | nil => intro found t h; simpa using h
    | cons x cs ih =>
      obtain ⟨k, u⟩ := x
      intro found t h
      simp only [List.foldl_cons]
      refine ih _ _ ?_
      simp only [Std.HashSet.mem_insertMany_list, List.contains_iff_mem]
      rcases h with h | ⟨k', s, h, ht⟩
      · exact .inl (.inl h)
      · rcases List.mem_cons.1 h with h | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact .inl (.inr ht)
        · exact .inr ⟨k', s, h, ht⟩
  have outer : ∀ (rs : List Regex) (found : Std.HashSet Regex) (t : Regex),
      (t ∈ found ∨ ∃ r ∈ rs, ∃ h s, (h, s) ∈ r.derive ∧ t ∈ s.unionParts) →
        t ∈ rs.foldl (init := found) fun found r => r.derive.foldl (init := found)
          fun found (_, s) => found.insertMany s.unionParts := by
    intro rs
    induction rs with
    | nil => intro found t h; simpa using h
    | cons r rs ih =>
      intro found t h
      simp only [List.foldl_cons]
      refine ih _ _ ?_
      rcases h with h | ⟨r', hr', h⟩
      · exact .inl (inner _ _ _ (.inl h))
      · rcases List.mem_cons.1 hr' with rfl | hr'
        · exact .inl (inner _ _ _ (.inr h))
        · exact .inr ⟨r', hr', h⟩
  have hspec := derive_spec hc r
  obtain ⟨h, hmem⟩ := Cases.exists_of_find hspec.1
  rw [hspec.2] at hmem
  rw [successors, Std.HashSet.mem_toList]
  exact outer _ _ _ (.inr ⟨r, hr, h, _, hmem, ht⟩)

theorem mem_after : ∀ {n : ℕ} {rs : List Regex} {u v : Text}, u.length = n → (∃ r ∈ rs, u ++ v ∈ r.language) →
    ∃ s ∈ after n rs, v ∈ s.language
  | 0, rs, u, v, hu, h => by
    obtain rfl := List.length_eq_zero_iff.1 hu
    simpa only [after, List.nil_append] using h
  | n + 1, rs, c :: u, v, hu, ⟨r, hr, h⟩ => by
    rw [after]
    have hc : c ≤ Text.maxChar := (Text.valid_cons.1 (valid_of_mem h)).1
    have hmem : u ++ v ∈ (r.deriv c).language := (mem_deriv hc).2 h
    split
    · next h0 => rw [List.isEmpty_iff.1 h0] at hr; simp at hr
    · obtain ⟨t, ht, hmem⟩ := mem_unionParts.1 hmem
      exact mem_after (by simpa using hu) ⟨t, mem_successors hr hc ht, hmem⟩

/-- The derivatives of these expressions are among others, and none matches the empty string. -/
def Explored (seen : Std.HashSet Regex) (new : List Regex) : Prop :=
  ∀ s ∈ seen, s.nullable = false ∧
    ∀ c ≤ Text.maxChar, ∀ t ∈ (s.deriv c).unionParts, t ∈ seen ∨ t ∈ new

theorem not_mem_of_explored {seen : Std.HashSet Regex} (h : Explored seen []) :
    ∀ {w : Text} {s : Regex}, s ∈ seen → w ∉ s.language
  | [], s, hs, hw => by
    have := (h s hs).1
    rw [nullable_iff.2 hw] at this
    simp at this
  | c :: w, s, hs, hw => by
    have hc : c ≤ Text.maxChar := (Text.valid_cons.1 (valid_of_mem hw)).1
    obtain ⟨t, ht, hw⟩ := mem_unionParts.1 ((mem_deriv hc).2 hw)
    rcases (h s hs).2 c hc t ht with h0 | h0
    · exact not_mem_of_explored h h0 hw
    · simp at h0

theorem explore_spec {short : Bool} : ∀ {n : ℕ} {seen : Std.HashSet Regex} {new : List Regex},
    Explored seen new → explore short n seen new = true →
      ∀ {w : Text}, (short = true → w.length ≤ n) → ∀ s, s ∈ seen ∨ s ∈ new → w ∉ s.language := by
  intro n
  induction n with
  | zero =>
    intro seen new hseen h w hlen s hs hw
    unfold explore at h
    split at h
    · simp at h
    · next hnew =>
      simp only [Bool.or_eq_true, List.isEmpty_iff] at h
      rcases h with h | rfl
      · obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 (hlen h))
        have hnull := nullable_iff.2 hw
        rcases hs with hs | hs
        · simp [(hseen s hs).1] at hnull
        · exact hnew (List.any_eq_true.2 ⟨s, hs, hnull⟩)
      · exact not_mem_of_explored hseen (hs.resolve_right (by simp)) hw
  | succ n ih =>
    intro seen new hseen h w hlen s hs hw
    unfold explore at h
    split at h
    · simp at h
    · next hnew =>
      dsimp only at h
      set seen' := seen.insertMany new with hseen'
      have hmem : ∀ s, s ∈ seen' ↔ s ∈ seen ∨ s ∈ new := by
        intro s
        rw [hseen', Std.HashSet.mem_insertMany_list]
        simp
      set next := (successors new).filter fun s => !seen'.contains s with hnext
      have hexplored : Explored seen' next := by
        intro s hs
        rw [hmem] at hs
        rcases hs with hs | hs
        · exact ⟨(hseen s hs).1, fun c hc t ht => .inl ((hmem _).2 ((hseen s hs).2 c hc t ht))⟩
        · refine ⟨by_contra fun h => hnew (List.any_eq_true.2 ⟨s, hs, by simpa using h⟩), ?_⟩
          intro c hc t ht
          by_cases h1 : t ∈ seen'
          · exact .inl h1
          · exact .inr (List.mem_filter.2 ⟨mem_successors hs hc ht, by simpa using h1⟩)
      have hs' := (hmem s).2 hs
      simp only [Bool.or_eq_true, List.isEmpty_iff] at h
      rcases h with h | h
      · rw [h] at hexplored
        exact not_mem_of_explored hexplored hs' hw
      · cases w with
        | nil =>
          have := (hexplored s hs').1
          rw [nullable_iff.2 hw] at this
          simp at this
        | cons c w =>
          have hc : c ≤ Text.maxChar := (Text.valid_cons.1 (valid_of_mem hw)).1
          obtain ⟨t, ht, hw⟩ := mem_unionParts.1 ((mem_deriv hc).2 hw)
          exact ih hexplored h (fun h => by simpa using hlen h) t ((hexplored s hs').2 c hc t ht) hw

theorem le_of_mem_pow {L : Language ℕ} {k : ℕ} (h : ∀ w ∈ L, k ≤ w.length) :
    ∀ (n : ℕ) {w : List ℕ}, w ∈ L ^ n → n * k ≤ w.length
  | 0, _, _ => by simp
  | n + 1, w, hw => by
    rw [pow_succ] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.1 hw
    have := le_of_mem_pow h n hu
    have := h v hv
    rw [List.length_append, Nat.succ_mul]
    omega

theorem mem_pow_le {L : Language ℕ} {k : ℕ} (h : ∀ w ∈ L, w.length ≤ k) :
    ∀ (n : ℕ) {w : List ℕ}, w ∈ L ^ n → w.length ≤ n * k
  | 0, w, hw => by
    rw [pow_zero, Language.mem_one] at hw
    simp [hw]
  | n + 1, w, hw => by
    rw [pow_succ] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.1 hw
    have := mem_pow_le h n hu
    have := h v hv
    rw [List.length_append, Nat.succ_mul]
    omega

theorem least_le : ∀ {r : Regex} {w : Text}, w ∈ r.language → r.least ≤ w.length
  | none, _, _ | star _, _, _ | comp _, _, _ => Nat.zero_le _
  | text s, w, h => by rw [(mem_text.1 h).1]; exact le_rfl
  | range _ _, w, h => by
    obtain ⟨c, rfl, _⟩ := mem_range.1 h
    exact le_rfl
  | append r s, w, h => by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_append.1 h
    rw [least, List.length_append]
    exact Nat.add_le_add (least_le hu) (least_le hv)
  | union r s, w, h => by
    rw [least]
    rcases mem_union.1 h with h | h <;> have := least_le h <;> omega
  | inter r s, w, h => by
    have := least_le (mem_inter.1 h).1
    have := least_le (mem_inter.1 h).2
    rw [least]
    omega
  | loop lo hi r, w, h => by
    obtain ⟨n, hlo, _, h⟩ := mem_loop.1 h
    exact (Nat.mul_le_mul_right _ hlo).trans (le_of_mem_pow (fun _ h => least_le h) n h)

theorem le_most : ∀ {r : Regex} {w : Text} {m : ℕ}, r.most = some m → w ∈ r.language → w.length ≤ m
  | none, _, _, _, h => absurd h not_mem_none
  | comp _, _, _, hm, _ => by simp [most] at hm
  | text s, w, m, hm, h => by
    rw [most, Option.some.injEq] at hm
    rw [(mem_text.1 h).1, hm]
  | range _ _, w, m, hm, h => by
    rw [most, Option.some.injEq] at hm
    obtain ⟨c, rfl, _⟩ := mem_range.1 h
    exact hm.le
  | append r s, w, m, hm, h => by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_append.1 h
    simp only [most] at hm
    split at hm
    · next a b ha hb =>
      obtain rfl := Option.some.inj hm
      rw [List.length_append]
      exact Nat.add_le_add (le_most ha hu) (le_most hb hv)
    · simp at hm
  | union r s, w, m, hm, h => by
    simp only [most] at hm
    split at hm
    · next a b ha hb =>
      obtain rfl := Option.some.inj hm
      rcases mem_union.1 h with h | h
      · exact (le_most ha h).trans (le_max_left _ _)
      · exact (le_most hb h).trans (le_max_right _ _)
    · simp at hm
  | inter r s, w, m, hm, h => by
    obtain ⟨hr, hs⟩ := mem_inter.1 h
    simp only [most] at hm
    split at hm
    · next a b ha hb =>
      obtain rfl := Option.some.inj hm
      exact le_min (le_most ha hr) (le_most hb hs)
    · next a ha _ =>
      obtain rfl := Option.some.inj hm
      exact le_most ha hr
    · next a _ hb =>
      obtain rfl := Option.some.inj hm
      exact le_most hb hs
    · simp at hm
  | star r, w, m, hm, h => by
    simp only [most] at hm
    split at hm
    · next h0 =>
      obtain rfl := Option.some.inj hm
      obtain ⟨ws, rfl, hws⟩ := Language.mem_kstar.1 h
      have : ws.flatten = [] := List.flatten_eq_nil_iff.2 fun u hu =>
        List.length_eq_zero_iff.1 (Nat.le_zero.1 (le_most h0 (hws u hu)))
      rw [this, List.length_nil]
    · simp at hm
  | loop lo hi r, w, m, hm, h => by
    obtain ⟨n, _, hhi, h⟩ := mem_loop.1 h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hm
    exact (mem_pow_le (fun _ h => le_most hk h) n h).trans (Nat.mul_le_mul_right _ hhi)

theorem noWord_spec {fuel : ℕ} {r : Regex} {lo : ℕ} {hi : Option ℕ}
    (h : noWord fuel r lo hi = true) {w : Text} (hlo : lo ≤ w.length)
    (hhi : ∀ n ∈ hi, w.length ≤ n) : w ∉ r.language := by
  intro hw
  unfold noWord at h
  split at h
  · next hlen =>
    simp only [Bool.or_eq_true, Option.any_eq_true, decide_eq_true_eq] at hlen
    rcases hlen with ⟨m, hm, hlt⟩ | ⟨n, hn, hlt⟩
    · have := le_most hm hw
      omega
    · have := hhi n hn
      have := least_le hw
      omega
  have hstart : ∃ s ∈ (if r = none then [] else [r]), w.take lo ++ w.drop lo ∈ s.language := by
    rw [List.take_append_drop]
    split
    · next h0 => rw [h0] at hw; exact absurd hw not_mem_none
    · exact ⟨r, by simp, hw⟩
  obtain ⟨s, hs, hmem⟩ := mem_after (n := lo) (by simpa using hlo) hstart
  have hexplored : ∀ new, Explored ∅ new := fun _ _ h => absurd h (by simp)
  dsimp only at h
  split at h
  · exact explore_spec (hexplored _) h (by simp) s (.inr hs) hmem
  · have := hhi _ rfl
    exact explore_spec (hexplored _) h (by simp; omega) s (.inr hs) hmem

theorem same_spec {fuel : ℕ} {r s : Regex} {b : Bool} (h : same fuel r s = some b) :
    b = true ∧ r.language = s.language := by
  unfold same at h
  dsimp only at h
  split at h
  · next hrs =>
    cases h
    exact ⟨rfl, by rw [← simplify_language r, hrs, simplify_language]⟩
  split at h
  · next hno =>
    cases h
    refine ⟨rfl, ?_⟩
    have key := fun w : Text => noWord_spec hno (w := w) (Nat.zero_le _) (by simp)
    simp only [mkUnion_language, Language.mem_add, mkInter_language, mem_inter, mkComp_language,
      mem_comp, simplify_language, not_or, not_and, not_not] at key
    ext w
    exact ⟨fun h => (key w).1 h (valid_of_mem h), fun h => (key w).2 h (valid_of_mem h)⟩
  · simp at h

end Regex

end Eremos
