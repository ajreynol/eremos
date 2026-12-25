import EremosProofs.Text

/-!
# Operators on strings

`TextOp.Means` says what an operator on strings gives for some values, without naming Logos.
`TextOp.eval_toSmt` shows that Logos says the same.
-/

namespace Eremos

open Smtm SmtEval

/-! ## Functions on strings -/

namespace Text

theorem shortest_text : ∀ {t s : Text}, s.valid = true →
    (Regex.text t).shortest s = if t.isPrefixOf s then some t.length else none
  | [], s, _ => by cases s <;> simp [Regex.shortest, Regex.nullable]
  | d :: t, [], _ => by simp [Regex.shortest, Regex.nullable]
  | d :: t, c :: s, h => by
    have ih := shortest_text (t := t) (valid_cons.1 h).2
    simp only [Regex.shortest, Regex.nullable, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      Regex.deriv, List.isPrefixOf]
    by_cases hc : c = d
    · subst hc
      simp only [ite_true, ih, BEq.rfl, Bool.true_and]
      split <;> rfl
    · have hc' : (d == c) = false := by simpa using fun h => hc h.symm
      simp only [hc, ite_false, hc', Bool.false_and, Bool.false_eq_true]
      have hnone : ∀ s : Text, (Regex.none).shortest s = none := by
        intro s
        induction s with
        | nil => rfl
        | cons c s ih => simp [Regex.shortest, Regex.nullable, Regex.deriv, ih]
      rw [hnone]
      rfl

theorem findFrom_text {t : Text} : ∀ {s : Text} (k : ℕ), s.valid = true →
    (Regex.text t).findFrom k s = (t.findFrom k s).map (·, t.length)
  | [], k, h => by
    unfold Regex.findFrom findFrom
    rw [shortest_text h]
    cases t <;> simp
  | c :: s, k, h => by
    unfold Regex.findFrom findFrom
    rw [shortest_text h]
    by_cases hp : t.isPrefixOf (c :: s) = true
    · simp [hp]
    · simp only [hp, Bool.false_eq_true, ite_false]
      exact findFrom_text (k + 1) (valid_cons.1 h).2

theorem indexIn_text {s t : Text} (h : s.valid = true) (i : ℤ) :
    (Regex.text t).indexIn s i = s.indexOf t i := by
  unfold Regex.indexIn indexOf
  rw [findFrom_text _ (valid_drop _ h)]
  split
  · rfl
  · cases t.findFrom i.toNat (s.drop i.toNat) <;> rfl

theorem replaceIn_text {s t u : Text} (h : s.valid = true) :
    (Regex.text t).replaceIn s u = s.replace t u := by
  unfold Regex.replaceIn replace
  rw [findFrom_text _ h]
  cases t.findFrom 0 s <;> rfl

theorem contains_iff {s t : Text} : (0 ≤ s.indexOf t 0) ↔ s.contains t = true := by
  have h0 : ¬((0 : ℤ) < 0 ∨ (s.length : ℤ) < 0) := by omega
  simp only [indexOf, h0, ite_false, contains, Int.toNat_zero, List.drop_zero]
  cases findFrom t 0 s <;> simp

theorem shortestPositive_text {t s : Text} (h : s.valid = true) :
    (Regex.text t).shortestPositive s =
      if t.isPrefixOf s ∧ t ≠ [] then some t.length else none := by
  cases s with
  | nil => cases t <;> simp [Regex.shortestPositive]
  | cons c s =>
    cases t with
    | nil =>
      have := shortest_text (t := [0]) (s := c :: s) h
      have hnone : ∀ s : Text, (Regex.none).shortest s = none := by
        intro s
        induction s with
        | nil => rfl
        | cons c s ih => simp [Regex.shortest, Regex.nullable, Regex.deriv, ih]
      simp [Regex.shortestPositive, Regex.deriv, hnone]
    | cons d t =>
      have := shortest_text (t := d :: t) h
      simp only [Regex.shortest, Regex.nullable, List.isEmpty_cons, Bool.false_eq_true,
        ite_false] at this
      rw [Regex.shortestPositive, this]
      simp

theorem replaceFrom_text {t u : Text} (ht : t ≠ []) : ∀ {s : Text} (k : ℕ), s.valid = true →
    (Regex.text t).replaceFrom u k s = replaceFrom t u k s
  | [], k, _ => by cases k <;> rfl
  | c :: s, k + 1, h => by
    rw [Regex.replaceFrom, replaceFrom]
    exact replaceFrom_text ht k (valid_cons.1 h).2
  | c :: s, 0, h => by
    have hs := (valid_cons.1 h).2
    rw [Regex.replaceFrom, replaceFrom, shortestPositive_text h]
    by_cases hp : t.isPrefixOf (c :: s) = true
    · simp only [hp, ne_eq, ht, not_false_eq_true, and_self, ite_true]
      rw [replaceFrom_text ht _ hs]
    · simp only [hp, false_and, Bool.false_eq_true, ite_false]
      rw [replaceFrom_text ht _ hs]

theorem replaceAll_text {s t u : Text} (h : s.valid = true) :
    (Regex.text t).replaceFrom u 0 s = s.replaceAll t u := by
  unfold replaceAll
  by_cases ht : t = []
  · subst ht
    simp only [List.isEmpty_nil, ite_true]
    induction s with
    | nil => rfl
    | cons c s ih =>
      rw [Regex.replaceFrom, shortestPositive_text h]
      simp [ih (valid_cons.1 h).2]
  · simp only [List.isEmpty_iff, ht, ite_false]
    exact replaceFrom_text ht 0 h

theorem extract_eq (s : Text) (i n : ℤ) : native_seq_extract (chars s) i n = chars (s.substr i n) := by
  unfold native_seq_extract substr
  simp only [length_chars, Bool.or_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast]
  by_cases h : i < 0 ∨ n ≤ 0
  · simp [h]
  · by_cases hlen : i ≥ s.length
    · have : s.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
      simp [h, hlen, this]
    · simp only [h, hlen, or_self, ite_false, chars_drop, chars_take]
      congr 1
      rw [List.take_eq_take_iff, List.length_drop]
      omega

/-! ### Characters of the results -/

theorem valid_iff {s : Text} : s.valid = true ↔ ∀ c ∈ s, c ≤ maxChar := by
  simp [valid, List.all_eq_true]

theorem valid_take {s : Text} (n : ℕ) (h : s.valid = true) : Text.valid (s.take n) = true :=
  valid_iff.2 fun c hc => valid_iff.1 h c (List.mem_of_mem_take hc)

theorem valid_substr {s : Text} (h : s.valid = true) (i n : ℤ) : (s.substr i n).valid = true := by
  unfold substr
  split
  · rfl
  · exact valid_take _ (valid_drop _ h)

theorem valid_ofCode (n : ℤ) : (ofCode n).valid = true := by
  unfold ofCode
  split
  · next h => rw [valid_iff]; simp; omega
  · rfl

theorem valid_ofInt (n : ℤ) : (ofInt n).valid = true := by
  unfold ofInt ofString
  split
  · rfl
  · next h =>
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h)
    rw [valid_iff]
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    have : d ∈ Nat.toDigits 10 m := by
      rwa [show toString (m : ℤ) = m.repr from rfl, Nat.repr, String.toList_ofList] at hd
    have hdigit := Nat.isDigit_of_mem_toDigits (by omega) (by omega) this
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hdigit
    have := hdigit.2
    rw [UInt32.le_iff_toNat_le] at this
    change d.val.toNat ≤ 57 at this
    change d.val.toNat ≤ 196607
    omega

end Text

theorem Regex.valid_replaceFrom {r : Regex} {t : Text} (ht : t.valid = true) :
    ∀ {s : Text} (k : ℕ), s.valid = true → (r.replaceFrom t k s).valid = true
  | [], k, _ => by cases k <;> rfl
  | c :: s, k + 1, h => valid_replaceFrom ht k (Text.valid_cons.1 h).2
  | c :: s, 0, h => by
    have hs := (Text.valid_cons.1 h).2
    rw [replaceFrom]
    split
    · exact Text.valid_append.2 ⟨ht, valid_replaceFrom ht _ hs⟩
    · exact Text.valid_cons.2 ⟨(Text.valid_cons.1 h).1, valid_replaceFrom ht _ hs⟩

theorem Regex.valid_replaceIn {r : Regex} {s t : Text} (hs : s.valid = true) (ht : t.valid = true) :
    (r.replaceIn s t).valid = true := by
  unfold replaceIn
  split
  · exact Text.valid_append.2 ⟨Text.valid_append.2 ⟨Text.valid_take _ hs, ht⟩, valid_drop _ hs⟩
  · exact hs

/-! ## What the operators mean -/

/-- What an operator gives for some values. -/
inductive TextOp.Means : TextOp → List Val → Val → Prop
  | value {f vs v} (h : value f vs = some v) : Means f vs v
  | same {r s} {b : Bool} (h : b = true ↔ r.language = s.language) : Means (.same r s) [] (.bool b)
  | difference {s t : Text} {d : ℤ} (h : s ≠ t → 0 ≤ d ∧ s[d.toNat]? ≠ t[d.toNat]?) :
      Means .difference [.text s, .text t] (.int d)

/-- The value in Logos, for the sorts that the operators have. -/
def Val.plain : Val → SmtValue
  | .bool b => .Boolean b
  | .int n => .Numeral n
  | .text s => textValue s
  | _ => .NotValue

/-- A value of one of the sorts that the operators have. -/
inductive Val.IsPlain : Val → Srt → Prop
  | bool (b : Bool) : IsPlain (.bool b) .bool
  | int (n : ℤ) : IsPlain (.int n) .int
  | text {s : Text} (h : s.valid = true) : IsPlain (.text s) .string

theorem Val.IsPlain.typeof {v : Val} {s : Srt} (h : v.IsPlain s) :
    __smtx_typeof_value v.plain = s.toSmt := by
  cases h with
  | bool | int => simp [plain, Srt.toSmt, __smtx_typeof_value]
  | text h => exact typeof_text h

theorem Val.IsPlain.canonical {v : Val} {s : Srt} (h : v.IsPlain s) (uc : SmtUSortDom) :
    __smtx_value_canonical uc v.plain = true := by
  cases h with
  | bool | int => simp [plain, __smtx_value_canonical]
  | text h => exact canonical_text uc h

theorem Regex.eval_toSmt (M : SmtModel) : ∀ {r : Regex}, r.valid = true →
    ∃ l, __smtx_model_eval M r.toSmt = .RegLan l ∧ Matches r l
  | .none, _ => ⟨_, by simp only [toSmt, __smtx_model_eval], .none⟩
  | .text s, _ => ⟨_, by
      simp only [toSmt, __smtx_model_eval, __smtx_model_eval_str_to_re, unpack_text], .text s⟩
  | .range lo hi, h => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, by simp only [toSmt, __smtx_model_eval, __smtx_model_eval_re_range, unpack_text],
      .range h.1 h.2⟩
  | .append r s, h => by
    simp only [valid, Bool.and_eq_true] at h
    obtain ⟨l, hl, hr⟩ := eval_toSmt M h.1
    obtain ⟨m, hm, hs⟩ := eval_toSmt M h.2
    exact ⟨_, by simp only [toSmt, __smtx_model_eval, hl, hm, __smtx_model_eval_re_concat],
      hr.append hs⟩
  | .union r s, h => by
    simp only [valid, Bool.and_eq_true] at h
    obtain ⟨l, hl, hr⟩ := eval_toSmt M h.1
    obtain ⟨m, hm, hs⟩ := eval_toSmt M h.2
    exact ⟨_, by simp only [toSmt, __smtx_model_eval, hl, hm, __smtx_model_eval_re_union],
      hr.union hs⟩
  | .inter r s, h => by
    simp only [valid, Bool.and_eq_true] at h
    obtain ⟨l, hl, hr⟩ := eval_toSmt M h.1
    obtain ⟨m, hm, hs⟩ := eval_toSmt M h.2
    exact ⟨_, by simp only [toSmt, __smtx_model_eval, hl, hm, __smtx_model_eval_re_inter],
      hr.inter hs⟩
  | .star r, h => by
    obtain ⟨l, hl, hr⟩ := eval_toSmt M (r := r) h
    exact ⟨_, by simp only [toSmt, __smtx_model_eval, hl, __smtx_model_eval_re_mult], hr.star⟩
  | .comp r, h => by
    obtain ⟨l, hl, hr⟩ := eval_toSmt M (r := r) h
    exact ⟨_, by simp only [toSmt, __smtx_model_eval, hl, __smtx_model_eval_re_comp], hr.comp⟩
  | .loop lo hi r, h => by
    obtain ⟨l, hl, hr⟩ := eval_toSmt M (r := r) h
    have hexp : ∀ n : ℕ, ∃ m, __smtx_re_exp_rec n (.RegLan l) = .RegLan m ∧ den m = den l ^ n := by
      intro n
      induction n with
      | zero => exact ⟨_, rfl, by rw [pow_zero]; rfl⟩
      | succ n ih =>
        obtain ⟨m, hm, hden⟩ := ih
        exact ⟨_, by rw [__smtx_re_exp_rec, hm, __smtx_model_eval_re_concat],
          by rw [den_concat, hden, pow_succ]⟩
    have hrec : ∀ n : ℕ, ∃ m, __smtx_re_loop_rec n (.Numeral lo) (.Numeral (lo + n : ℕ)) (.RegLan l) =
        .RegLan m ∧ ∀ w, w ∈ den m ↔ ∃ k, lo ≤ k ∧ k ≤ lo + n ∧ w ∈ den l ^ k := by
      intro n
      induction n with
      | zero =>
        obtain ⟨m, hm, hden⟩ := hexp lo
        refine ⟨m, by simpa [__smtx_re_loop_rec, __smtx_model_eval_re_exp, native_int_to_nat] using hm,
          fun w => ?_⟩
        rw [hden]
        exact ⟨fun h => ⟨lo, le_rfl, le_rfl, h⟩, fun ⟨k, h1, h2, hw⟩ => by
          rwa [show k = lo by omega] at hw⟩
      | succ n ih =>
        obtain ⟨m, hm, hden⟩ := ih
        obtain ⟨m', hm', hden'⟩ := hexp (lo + (n + 1))
        have hpred : native_zplus ((lo + (n + 1) : ℕ) : ℤ) (native_zneg 1) = ((lo + n : ℕ) : ℤ) := by
          simp only [native_zplus, native_zneg]
          push_cast
          ring
        have hnat : native_int_to_nat ((lo + (n + 1) : ℕ) : ℤ) = lo + (n + 1) := by
          simp only [native_int_to_nat, Int.toNat_natCast]
        refine ⟨native_re_union m m', ?_, fun w => ?_⟩
        · rw [__smtx_re_loop_rec, hpred, hm, __smtx_model_eval_re_exp, hnat, hm',
            __smtx_model_eval_re_union]
        · rw [den_union, Language.mem_add, hden, hden']
          constructor
          · rintro (⟨k, h1, h2, h⟩ | h)
            · exact ⟨k, h1, by omega, h⟩
            · exact ⟨_, by omega, le_rfl, h⟩
          · rintro ⟨k, h1, h2, h⟩
            by_cases hk : k ≤ lo + n
            · exact .inl ⟨k, h1, hk, h⟩
            · obtain rfl : k = lo + (n + 1) := by omega
              exact .inr h
    by_cases hlt : hi < lo
    · refine ⟨native_re_none, ?_, fun w hw => ?_⟩
      · simp [toSmt, __smtx_model_eval, hl, __smtx_model_eval_re_loop, __smtx_model_eval_gt,
          __smtx_model_eval_lt, __smtx_model_eval_ite, native_zlt, hlt]
      · rw [mem_loop]
        exact ⟨fun h => absurd h (Language.notMem_zero _), fun ⟨n, h1, h2, _⟩ => by omega⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
      obtain ⟨m, hm, hden⟩ := hrec n
      have hdiff : native_int_to_nat (native_zplus ((lo + n : ℕ) : ℤ) (native_zneg lo)) = n := by
        simp [native_int_to_nat, native_zplus, native_zneg]
      refine ⟨m, ?_, fun w hw => ?_⟩
      · have hgt : ¬((lo + n : ℕ) : ℤ) < lo := by omega
        simp only [toSmt, __smtx_model_eval, hl, __smtx_model_eval_re_loop, __smtx_model_eval_gt,
          __smtx_model_eval_lt, native_zlt, hgt, decide_false, __smtx_model_eval_ite, hdiff]
        exact hm
      · rw [hden, mem_loop]
        exact exists_congr fun k => and_congr_right fun _ => and_congr_right fun _ => hr.pow k w hw

theorem Regex.eval_congr (M N : SmtModel) (r : Regex) :
    __smtx_model_eval M r.toSmt = __smtx_model_eval N r.toSmt := by
  induction r <;> simp only [toSmt, __smtx_model_eval, *]

theorem TextOp.eval_congr {M N : SmtModel} (f : TextOp) {ts us : List SmtTerm}
    (h : ts.map (__smtx_model_eval M) = us.map (__smtx_model_eval N)) :
    __smtx_model_eval M (f.toSmt ts) = __smtx_model_eval N (f.toSmt us) := by
  have hr := Regex.eval_congr M N
  have hlen : ts.length = us.length := by simpa using congrArg List.length h
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ts⟩⟩⟩⟩ := ts <;>
    obtain _ | ⟨a', _ | ⟨b', _ | ⟨c', _ | ⟨d', us⟩⟩⟩⟩ := us <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  all_goals
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    cases f <;> first
      | (simp only [toSmt, __smtx_model_eval]; done)
      | (simp only [toSmt, __smtx_model_eval, h]; done)
      | simp only [toSmt, __smtx_model_eval, h, hr]

/-! ## Evaluation -/

theorem TextOp.isPlain_of_value {f : TextOp} {vs : List Val} {v : Val} (h : f.value vs = some v)
    (hvs : vs.all Val.validText = true) : List.Forall₂ Val.IsPlain vs f.params := by
  unfold value at h
  split at h <;> try (simp at h; done)
  all_goals
    simp only [List.all_cons, List.all_nil, Val.validText, Bool.and_eq_true, Bool.and_true] at hvs
    simp only [params]
    first
      | exact .nil
      | exact .cons (.int _) .nil
      | exact .cons (.text hvs) .nil
      | exact .cons (.text hvs) (.cons (.int _) .nil)
      | exact .cons (.text hvs) (.cons (.int _) (.cons (.int _) .nil))
      | exact .cons (.text hvs.1) (.cons (.text hvs.2) .nil)
      | exact .cons (.text hvs.1) (.cons (.text hvs.2) (.cons (.int _) .nil))
      | exact .cons (.text hvs.1) (.cons (.text hvs.2.1) (.cons (.text hvs.2.2) .nil))

/-- What `eval` gives is the only value that an operator can have. -/
theorem TextOp.eval_spec {f : TextOp} {vs : List Val} {v : Val} (h : f.eval vs = some v) :
    f.valid = true ∧ List.Forall₂ Val.IsPlain vs f.params ∧ ∀ w, f.Means vs w → w = v := by
  unfold eval at h
  split at h
  · next hall =>
    simp only [Bool.and_eq_true] at hall
    refine ⟨hall.1.1, ?_⟩
    split at h
    · next r s =>
      split at h
      · next hvs =>
        obtain rfl := List.isEmpty_iff.1 hvs
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
        refine ⟨.nil, fun w hw => ?_⟩
        cases hw with
        | value h => simp [value] at h
        | same h => rw [Bool.eq_iff_iff.2 (h.trans (iff_of_true (Regex.same_spec hb).2
            (Regex.same_spec hb).1))]
      · simp at h
    · refine ⟨isPlain_of_value h hall.1.2, fun w hw => ?_⟩
      cases hw with
      | value h' => exact Option.some.inj (h'.symm.trans h)
      | same _ | difference _ => simp [value] at h
  · simp at h

theorem Val.IsPlain.eq_text {v : Val} (h : v.IsPlain .string) :
    ∃ s, v = .text s ∧ s.valid = true := by
  cases h with
  | text h => exact ⟨_, rfl, h⟩

theorem Val.IsPlain.eq_int {v : Val} (h : v.IsPlain .int) : ∃ n, v = .int n := by
  cases h
  exact ⟨_, rfl⟩

theorem Val.exists_plain {f : TextOp} {us : List SmtValue}
    (h : List.Forall₂ (fun u s => __smtx_typeof_value u = Srt.toSmt s) us f.params) :
    ∃ vs : List Val, us = vs.map Val.plain ∧ List.Forall₂ Val.IsPlain vs f.params := by
  have hf : ∀ s ∈ f.params, s = .int ∨ s = .string := by cases f <;> simp [TextOp.params]
  generalize f.params = ss at h hf
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | @cons u s us ss hu _ ih =>
    obtain ⟨vs, rfl, hvs⟩ := ih fun s hs => hf s (List.mem_cons_of_mem _ hs)
    rcases hf s List.mem_cons_self with rfl | rfl
    · obtain ⟨n, rfl⟩ := eq_numeral_of_typeof hu
      exact ⟨.int n :: vs, rfl, .cons (.int n) hvs⟩
    · obtain ⟨t, ht, rfl⟩ := eq_text_of_typeof hu
      exact ⟨.text t :: vs, rfl, .cons (.text ht) hvs⟩

section Lists

variable {α β : Type*} {R : α → β → Prop} {f : α → β}

theorem forall₂_nil {as : List α} (h : List.Forall₂ R as []) : as = [] := by
  cases h
  rfl

theorem forall₂_one {as : List α} {x : β} (h : List.Forall₂ R as [x]) : ∃ a, as = [a] ∧ R a x := by
  rcases h with _ | ⟨h1, _ | _⟩
  exact ⟨_, rfl, h1⟩

theorem forall₂_two {as : List α} {x y : β} (h : List.Forall₂ R as [x, y]) :
    ∃ a b, as = [a, b] ∧ R a x ∧ R b y := by
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  exact ⟨_, _, rfl, h1, h2⟩

theorem forall₂_three {as : List α} {x y z : β} (h : List.Forall₂ R as [x, y, z]) :
    ∃ a b c, as = [a, b, c] ∧ R a x ∧ R b y ∧ R c z := by
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩
  exact ⟨_, _, _, rfl, h1, h2, h3⟩

theorem map_one {as : List α} {x : β} (h : as.map f = [x]) : ∃ a, as = [a] ∧ f a = x := by
  match as, h with
  | [a], h => exact ⟨a, rfl, by simpa using h⟩

theorem map_two {as : List α} {x y : β} (h : as.map f = [x, y]) :
    ∃ a b, as = [a, b] ∧ f a = x ∧ f b = y := by
  match as, h with
  | [a, b], h => exact ⟨a, b, rfl, by simpa using h⟩

theorem map_three {as : List α} {x y z : β} (h : as.map f = [x, y, z]) :
    ∃ a b c, as = [a, b, c] ∧ f a = x ∧ f b = y ∧ f c = z := by
  match as, h with
  | [a, b, c], h => exact ⟨a, b, c, rfl, by simpa using h⟩

end Lists

theorem elem_typeof_text (s : Text) : __smtx_elem_typeof_seq_value (native_pack_string s) = .Char :=
  elem_typeof_pack _ _

theorem native_str_replace_re_all_eq {r : Regex} {l : SmtRegLan} (h : Matches r l) {s t : Text}
    (hs : s.valid = true) :
    native_str_replace_re_all (chars s) l (chars t) = chars (r.replaceFrom t 0 s) := by
  rw [native_str_replace_re_all, impl_native_re_replace_all_nonempty_list, length_chars,
    replace_re_all_eq h t _ s (Nat.lt_succ_self _) hs]

theorem Matches.eval_eq {r s : Regex} {l m : SmtRegLan} (hr : Matches r l) (hs : Matches s m) :
    ∃ b : Bool, __smtx_model_eval_eq (.RegLan l) (.RegLan m) = .Boolean b ∧
      (b = true ↔ r.language = s.language) := by
  have key : (∀ t : native_String, SmtEval.native_string_valid t = true →
      native_str_in_re (impl_native_string_to_values t) l =
        native_str_in_re (impl_native_string_to_values t) m) ↔ r.language = s.language := by
    have hvalid : ∀ t : Text, SmtEval.native_string_valid t = true ↔ t.valid = true := fun t => by
      rw [Text.valid_iff, SmtEval.native_string_valid, List.all_eq_true]
      exact forall₂_congr fun c _ => char_valid_iff
    constructor
    · intro h
      ext (t : Text)
      have : t.valid = true → (t ∈ r.language ↔ t ∈ s.language) := fun ht => by
        have := h t ((hvalid t).2 ht)
        change native_str_in_re (chars t) l = native_str_in_re (chars t) m at this
        rwa [in_re_eq hr ht, in_re_eq hs ht, Bool.eq_iff_iff, Regex.accepts_iff ht,
          Regex.accepts_iff ht] at this
      exact ⟨fun h => (this (Regex.valid_of_mem h)).1 h, fun h => (this (Regex.valid_of_mem h)).2 h⟩
    · intro h t ht
      change native_str_in_re (chars t) l = native_str_in_re (chars t) m
      rw [in_re_eq hr ((hvalid t).1 ht), in_re_eq hs ((hvalid t).1 ht), Bool.eq_iff_iff,
        Regex.accepts_iff ((hvalid t).1 ht), Regex.accepts_iff ((hvalid t).1 ht), h]
  rw [__smtx_model_eval_eq]
  split
  · next h => exact ⟨_, rfl, by simpa using key.1 h⟩
  · next h => exact ⟨_, rfl, by simpa using fun h' => h (key.2 h')⟩

open Classical in
/-- The value at a place, for the function in Logos, which has no name. -/
theorem difference_spec (f : SmtSeq → ℕ → SmtValue) (h0 : ∀ v q, f (.cons v q) 0 = v)
    (h1 : ∀ v q n, f (.cons v q) (n + 1) = f q n) (h2 : ∀ T n, f (.empty T) n = .NotValue)
    (s t : Text) : ∃ d : ℤ, (s ≠ t → 0 ≤ d ∧ s[d.toNat]? ≠ t[d.toNat]?) ∧
      (if h : ∃ i : ℕ, native_not (native_veq (f (native_pack_string s) i)
          (f (native_pack_string t) i)) = true then
        SmtValue.Numeral (Int.ofNat (choose h)) else .Numeral (-1)) = SmtValue.Numeral d := by
  have hf : ∀ (s : Text) (i : ℕ), f (native_pack_string s) i = (s[i]?).elim .NotValue .Char := by
    intro s
    induction s with
    | nil => exact fun i => h2 _ i
    | cons c s ih =>
      intro i
      cases i with
      | zero => exact h0 _ _
      | succ i => exact (h1 _ _ i).trans (by rw [List.getElem?_cons_succ]; exact ih i)
  have hiff : ∀ i, native_not (native_veq (f (native_pack_string s) i)
      (f (native_pack_string t) i)) = true ↔ s[i]? ≠ t[i]? := by
    intro i
    simp only [hf, native_not, native_veq, Bool.not_eq_true', decide_eq_false_iff_not]
    refine not_congr ⟨fun h => ?_, fun h => by rw [h]⟩
    cases hs : s[i]? <;> cases ht : t[i]? <;> simp [hs, ht] at h ⊢
    exact h
  split
  · next h =>
    refine ⟨_, fun _ => ⟨Int.natCast_nonneg _, ?_⟩, rfl⟩
    exact (hiff _).1 (Classical.choose_spec h)
  · next h =>
    refine ⟨_, fun hne => absurd (List.ext_getElem? fun i => ?_) hne, rfl⟩
    by_contra hi
    exact h ⟨i, (hiff i).2 hi⟩

theorem seq_diff_eq (s t : Text) : ∃ d : ℤ, (s ≠ t → 0 ≤ d ∧ s[d.toNat]? ≠ t[d.toNat]?) ∧
    __smtx_model_eval_seq_diff (.Seq (native_pack_string s)) (.Seq (native_pack_string t)) =
      .Numeral d := by
  rw [__smtx_model_eval_seq_diff]
  exact difference_spec _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) s t

/-- The value of an operator in Logos is one that `Means` allows. -/
theorem TextOp.eval_toSmt (M : SmtModel) {f : TextOp} (hf : f.valid = true) {ts : List SmtTerm}
    {vs : List Val} (hts : ts.map (__smtx_model_eval M) = vs.map Val.plain)
    (hvs : List.Forall₂ Val.IsPlain vs f.params) :
    ∃ v : Val, f.Means vs v ∧ __smtx_model_eval M (f.toSmt ts) = v.plain ∧ v.IsPlain f.result := by
  cases f with
  | literal s =>
    obtain rfl := forall₂_nil hvs
    obtain rfl := List.map_eq_nil_iff.1 hts
    exact ⟨_, .value rfl, by simp only [toSmt, __smtx_model_eval]; rfl, .text hf⟩
  | same r s =>
    obtain rfl := forall₂_nil hvs
    obtain rfl := List.map_eq_nil_iff.1 hts
    simp only [valid, Bool.and_eq_true] at hf
    obtain ⟨l, hl, hr⟩ := Regex.eval_toSmt M hf.1
    obtain ⟨m, hm, hs⟩ := Regex.eval_toSmt M hf.2
    obtain ⟨b, hb, h⟩ := hr.eval_eq hs
    exact ⟨_, .same h, by simp only [toSmt, __smtx_model_eval, hl, hm, hb, Val.plain], .bool b⟩
  | length =>
    obtain ⟨_, rfl, h1⟩ := forall₂_one hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨a, rfl, ha⟩ := map_one hts
    exact ⟨_, .value rfl, by
      simp only [toSmt, __smtx_model_eval, ha, Val.plain, textValue, __smtx_model_eval_str_len,
        unpack_text, native_seq_len, length_chars, Int.ofNat_eq_natCast], .int _⟩
  | toCode =>
    obtain ⟨_, rfl, h1⟩ := forall₂_one hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨a, rfl, ha⟩ := map_one hts
    refine ⟨_, .value rfl, ?_, .int _⟩
    simp only [toSmt, __smtx_model_eval, ha, Val.plain, textValue, __smtx_model_eval_str_to_code,
      unpack_string]
    congr 1
    match s with
    | [] | _ :: _ :: _ => rfl
    | [c] => simp [native_str_to_code, Text.toCode, char_valid_iff]
  | toInt =>
    obtain ⟨_, rfl, h1⟩ := forall₂_one hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨a, rfl, ha⟩ := map_one hts
    refine ⟨_, .value rfl, ?_, .int _⟩
    simp only [toSmt, __smtx_model_eval, ha, Val.plain, textValue, __smtx_model_eval_str_to_int,
      unpack_string]
    congr 1
    cases s with
    | nil => rfl
    | cons c s =>
      have : (impl_native_char_is_digit : ℕ → Bool) = Text.isDigit := rfl
      simp only [native_str_to_int, Text.toInt, List.isEmpty_cons, Bool.false_or, this]
      cases List.all (c :: s) Text.isDigit <;> rfl
  | member r =>
    obtain ⟨_, rfl, h1⟩ := forall₂_one hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨a, rfl, ha⟩ := map_one hts
    obtain ⟨l, hl, hr⟩ := Regex.eval_toSmt M (r := r) hf
    exact ⟨_, .value rfl, by
      simp only [toSmt, __smtx_model_eval, ha, hl, Val.plain, textValue,
        __smtx_model_eval_str_in_re, unpack_text, in_re_eq hr hs, Regex.fits_eq hs], .bool _⟩
  | ofCode =>
    obtain ⟨_, rfl, h1⟩ := forall₂_one hvs
    obtain ⟨n, rfl⟩ := h1.eq_int
    obtain ⟨a, rfl, ha⟩ := map_one hts
    refine ⟨_, .value rfl, ?_, .text (Text.valid_ofCode n)⟩
    simp only [toSmt, __smtx_model_eval, ha, Val.plain, __smtx_model_eval_str_from_code, textValue]
    congr 2
    unfold native_str_from_code Text.ofCode
    have : (decide (0 ≤ n) && native_char_valid n.toNat) = true ↔ 0 ≤ n ∧ n ≤ Text.maxChar := by
      rw [Bool.and_eq_true, decide_eq_true_eq, char_valid_iff]
      omega
    simp only [this]
    rfl
  | ofInt =>
    obtain ⟨_, rfl, h1⟩ := forall₂_one hvs
    obtain ⟨n, rfl⟩ := h1.eq_int
    obtain ⟨a, rfl, ha⟩ := map_one hts
    refine ⟨_, .value rfl, ?_, .text (Text.valid_ofInt n)⟩
    simp only [toSmt, __smtx_model_eval, ha, Val.plain, __smtx_model_eval_str_from_int, textValue]
    rfl
  | append =>
    obtain ⟨_, _, rfl, h1, h2⟩ := forall₂_two hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨t, rfl, ht⟩ := h2.eq_text
    obtain ⟨a, b, rfl, ha, hb⟩ := map_two hts
    exact ⟨_, .value rfl, by
      simp only [toSmt, __smtx_model_eval, ha, hb, Val.plain, textValue,
        __smtx_model_eval_str_concat, unpack_text, elem_typeof_text, native_seq_concat,
        ← chars_append, pack_chars], .text (Text.valid_append.2 ⟨hs, ht⟩)⟩
  | contains =>
    obtain ⟨_, _, rfl, h1, h2⟩ := forall₂_two hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨t, rfl, ht⟩ := h2.eq_text
    obtain ⟨a, b, rfl, ha, hb⟩ := map_two hts
    refine ⟨_, .value rfl, ?_, .bool _⟩
    simp only [toSmt, __smtx_model_eval, ha, hb, Val.plain, textValue,
      __smtx_model_eval_str_contains, unpack_text, native_seq_contains, native_seq_indexof,
      indexof_re_eq (.text t) hs, Text.indexIn_text hs]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact Text.contains_iff
  | less =>
    obtain ⟨_, _, rfl, h1, h2⟩ := forall₂_two hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨t, rfl, ht⟩ := h2.eq_text
    obtain ⟨a, b, rfl, ha, hb⟩ := map_two hts
    exact ⟨_, .value rfl, by
      simp only [toSmt, __smtx_model_eval, ha, hb, Val.plain, textValue,
        __smtx_model_eval_str_lt, unpack_string]; rfl, .bool _⟩
  | replaceIn r =>
    obtain ⟨_, _, rfl, h1, h2⟩ := forall₂_two hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨t, rfl, ht⟩ := h2.eq_text
    obtain ⟨a, b, rfl, ha, hb⟩ := map_two hts
    obtain ⟨l, hl, hr⟩ := Regex.eval_toSmt M (r := r) hf
    exact ⟨_, .value rfl, by
      simp only [toSmt, __smtx_model_eval, ha, hb, hl, Val.plain, textValue,
        __smtx_model_eval_str_replace_re, unpack_text, elem_typeof_text, replace_re_eq hr hs,
        pack_chars], .text (Regex.valid_replaceIn hs ht)⟩
  | replaceAllIn r =>
    obtain ⟨_, _, rfl, h1, h2⟩ := forall₂_two hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨t, rfl, ht⟩ := h2.eq_text
    obtain ⟨a, b, rfl, ha, hb⟩ := map_two hts
    obtain ⟨l, hl, hr⟩ := Regex.eval_toSmt M (r := r) hf
    exact ⟨_, .value rfl, by
      simp only [toSmt, __smtx_model_eval, ha, hb, hl, Val.plain, textValue,
        __smtx_model_eval_str_replace_re_all, unpack_text, elem_typeof_text,
        native_str_replace_re_all_eq hr hs, pack_chars], .text (Regex.valid_replaceFrom ht _ hs)⟩
  | difference =>
    obtain ⟨_, _, rfl, h1, h2⟩ := forall₂_two hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨t, rfl, ht⟩ := h2.eq_text
    obtain ⟨a, b, rfl, ha, hb⟩ := map_two hts
    obtain ⟨d, h, hd⟩ := seq_diff_eq s t
    exact ⟨_, .difference h, by
      simp only [toSmt, __smtx_model_eval, ha, hb, Val.plain, textValue, hd], .int d⟩
  | indexIn r =>
    obtain ⟨_, _, rfl, h1, h2⟩ := forall₂_two hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨i, rfl⟩ := h2.eq_int
    obtain ⟨a, b, rfl, ha, hb⟩ := map_two hts
    obtain ⟨l, hl, hr⟩ := Regex.eval_toSmt M (r := r) hf
    exact ⟨_, .value rfl, by
      simp only [toSmt, __smtx_model_eval, ha, hb, hl, Val.plain, textValue,
        __smtx_model_eval_str_indexof_re, unpack_text, indexof_re_eq hr hs], .int _⟩
  | substr =>
    obtain ⟨_, _, _, rfl, h1, h2, h3⟩ := forall₂_three hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨i, rfl⟩ := h2.eq_int
    obtain ⟨n, rfl⟩ := h3.eq_int
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := map_three hts
    exact ⟨_, .value rfl, by
      simp only [toSmt, __smtx_model_eval, ha, hb, hc, Val.plain, textValue,
        __smtx_model_eval_str_substr, unpack_text, elem_typeof_text, Text.extract_eq, pack_chars],
      .text (Text.valid_substr hs i n)⟩
  | indexOf =>
    obtain ⟨_, _, _, rfl, h1, h2, h3⟩ := forall₂_three hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨t, rfl, ht⟩ := h2.eq_text
    obtain ⟨i, rfl⟩ := h3.eq_int
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := map_three hts
    exact ⟨_, .value rfl, by
      simp only [toSmt, __smtx_model_eval, ha, hb, hc, Val.plain, textValue,
        __smtx_model_eval_str_indexof, unpack_text, native_seq_indexof,
        indexof_re_eq (.text t) hs, Text.indexIn_text hs], .int _⟩
  | replace =>
    obtain ⟨_, _, _, rfl, h1, h2, h3⟩ := forall₂_three hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨t, rfl, ht⟩ := h2.eq_text
    obtain ⟨u, rfl, hu⟩ := h3.eq_text
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := map_three hts
    exact ⟨_, .value rfl, by
      simp only [toSmt, __smtx_model_eval, ha, hb, hc, Val.plain, textValue,
        __smtx_model_eval_str_replace, unpack_text, elem_typeof_text, native_seq_replace,
        replace_re_eq (.text t) hs, Text.replaceIn_text hs, pack_chars],
      .text (Text.replaceIn_text (t := t) (u := u) hs ▸ Regex.valid_replaceIn hs hu)⟩
  | replaceAll =>
    obtain ⟨_, _, _, rfl, h1, h2, h3⟩ := forall₂_three hvs
    obtain ⟨s, rfl, hs⟩ := h1.eq_text
    obtain ⟨t, rfl, ht⟩ := h2.eq_text
    obtain ⟨u, rfl, hu⟩ := h3.eq_text
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := map_three hts
    exact ⟨_, .value rfl, by
      simp only [toSmt, __smtx_model_eval, ha, hb, hc, Val.plain, textValue,
        __smtx_model_eval_str_replace_all, unpack_text, elem_typeof_text, native_seq_replace_all,
        native_str_replace_re_all_eq (.text t) hs, Text.replaceAll_text hs, pack_chars],
      .text (Text.replaceAll_text (t := t) (u := u) hs ▸ Regex.valid_replaceFrom hu 0 hs)⟩

end Eremos
