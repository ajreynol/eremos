import Eremos.Cover.TextAxioms
import EremosProofs.Cover.Position
import EremosProofs.TextFacts

/-!
# The axioms about strings hold

`TextTables.Right` says what the tables have to do with the values of the nodes, and
`TextAxiom.covers_sound` that every cover has a member that holds.
-/

namespace Eremos.Cover

open Smtm

/-- The tables agree with the values. -/
structure TextTables.Right (t : TextTables) (v : ℕ → SmtValue) : Prop where
  node : ∀ i n, t.node i = some n → n.op.Spec (n.args.map v) (v i)
  linear : ∀ i, (t.linear i).eval (numOf v) = numOf v i
  length : ∀ i x, t.length i = some x → ∃ s : Text, v i = textValue s ∧ x.eval (numOf v) = s.length
  int : ∀ i, t.sort i = some .int → ∃ k, v i = .Numeral k
  string : ∀ i, t.sort i = some .string → ∃ s : Text, v i = textValue s
  valid : ∀ (i : ℕ) (s : Text), v i = textValue s → s.valid = true

/-! ## Literals -/

/-- What a literal says. -/
def Literal.True (v : ℕ → SmtValue) : Literal → Prop
  | .nonneg x => 0 ≤ x.eval (numOf v)
  | .is n b => v n = .Boolean b

def Clause.True (v : ℕ → SmtValue) (c : Clause) : Prop := ∃ l ∈ c, l.True v

section

variable {v : ℕ → SmtValue}

theorem true_nil : ¬Clause.True v [] := by simp [Clause.True]

theorem true_cons {l : Literal} {c : Clause} : Clause.True v (l :: c) ↔ l.True v ∨ Clause.True v c := by
  simp [Clause.True]

theorem true_append {c d : Clause} : Clause.True v (c ++ d) ↔ Clause.True v c ∨ Clause.True v d := by
  simp [Clause.True, or_and_right, exists_or]

theorem true_is {n : ℕ} {b : Bool} : (Literal.is n b).True v ↔ v n = .Boolean b := Iff.rfl

theorem true_le {x y : Linear} : (Literal.le x y).True v ↔ x.eval (numOf v) ≤ y.eval (numOf v) := by
  simp [Literal.le, Literal.True]

theorem true_lt {x y : Linear} : (Literal.lt x y).True v ↔ x.eval (numOf v) < y.eval (numOf v) := by
  simp only [Literal.lt, Literal.True, Linear.eval_add, Linear.eval_sub, Linear.eval_const]
  omega

theorem true_negative {x : Linear} : (Literal.negative x).True v ↔ x.eval (numOf v) < 0 := by
  simp only [Literal.negative, Literal.True, Linear.eval_sub, Linear.eval_const]
  omega

theorem true_atMost {x : Linear} {k : ℤ} : (Literal.atMost x k).True v ↔ x.eval (numOf v) ≤ k := by
  rw [Literal.atMost, true_le, Linear.eval_const]

theorem true_atLeast {x : Linear} {k : ℤ} : (Literal.atLeast x k).True v ↔ k ≤ x.eval (numOf v) := by
  rw [Literal.atLeast, true_le, Linear.eval_const]

variable {t : TextTables} (ht : t.Right v)
include ht

theorem comparison_sound {j : ℕ} {y : Linear} (h : Literal.comparison t j = some y) :
    v j = .Boolean (decide (0 ≤ y.eval (numOf v))) := by
  unfold Literal.comparison at h
  split at h
  · next a b hj =>
    obtain rfl := Option.some.inj h
    obtain ⟨x, y, hxy, hj⟩ := spec_le (ht.node _ _ hj)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy
    rw [hj, Linear.eval_sub, ht.linear, ht.linear, numOf_numeral hxy.1, numOf_numeral hxy.2]
    simp
  · simp at h

theorem Literal.member_sound {atoms : List ℕ} {l : Literal} {ms : List (ℕ × Dom)}
    (h : l.member t atoms = some ms) (hl : l.True v) : ∃ m ∈ ms, v m.1 ∈ m.2 := by
  cases l with
  | is n b =>
    obtain rfl := Option.some.inj h
    exact ⟨_, List.mem_singleton_self _, by rw [show v n = _ from hl]; exact Dom.mem_bool.2 rfl⟩
  | nonneg x =>
    simp only [Literal.member] at h
    simp only [Literal.True] at hl
    split at h
    · next hx =>
      rw [Linear.eval_of_terms _ hx] at hl
      split at h
      · omega
      · simp at h
    · next n k hx =>
      split at h
      · next hsort =>
        obtain ⟨m, hm⟩ := ht.int n hsort
        have hval : x.eval (numOf v) = x.const + k * m := by
          simp [Linear.eval, hx, Linear.evalTerms, numOf_numeral hm]
        rw [hval] at hl
        split at h
        · next hk =>
          obtain rfl := Option.some.inj h
          refine ⟨_, List.mem_singleton_self _, ?_⟩
          rw [hm]
          refine Dom.mem_atLeast.2 (Int.neg_le_of_neg_le ?_)
          rw [Int.le_ediv_iff_mul_le hk]
          linarith [Int.mul_comm m k, Int.neg_mul m k]
        · split at h
          · next hk =>
            obtain rfl := Option.some.inj h
            refine ⟨_, List.mem_singleton_self _, ?_⟩
            rw [hm]
            refine Dom.mem_atMost.2 ?_
            rw [Int.le_ediv_iff_mul_le (by omega)]
            linarith [Int.mul_comm m k, Int.mul_neg m k]
          · simp at h
      · simp at h
    · obtain ⟨j, _, hj⟩ := List.exists_of_findSome?_eq_some h
      split at hj
      · next y hy =>
        have hval := comparison_sound ht hy
        split at hj
        · next hyx =>
          obtain rfl := Option.some.inj hj
          refine ⟨_, List.mem_singleton_self _, ?_⟩
          rw [hval, hyx, decide_eq_true hl]
          exact Dom.mem_bool.2 rfl
        · split at hj
          · next hyx =>
            obtain rfl := Option.some.inj hj
            refine ⟨_, List.mem_singleton_self _, ?_⟩
            rw [hval, hyx, Linear.eval_sub, Linear.eval_const, decide_eq_false (by omega)]
            exact Dom.mem_bool.2 rfl
          · simp at hj
      · simp at hj

theorem Clause.cover_sound {atoms : List ℕ} {c : Clause} {ms : List (ℕ × Dom)}
    (h : Clause.cover t atoms c = some ms) (hc : Clause.True v c) : Holds ms v := by
  obtain ⟨lists, hlists, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨l, hl, htrue⟩ := hc
  obtain ⟨ms, hms, hmem⟩ : ∃ ms ∈ lists, l.member t atoms = some ms := by
    clear h
    induction c generalizing lists with
    | nil => simp at hl
    | cons m c ih =>
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at hlists
      obtain ⟨ms, hms, rest, hrest, rfl⟩ := hlists
      rcases List.mem_cons.1 hl with rfl | hl
      · exact ⟨ms, List.mem_cons_self, hms⟩
      · obtain ⟨ms, hmem, h⟩ := ih _ hrest hl
        exact ⟨ms, List.mem_cons_of_mem _ hmem, h⟩
  obtain ⟨m, hm, hval⟩ := Literal.member_sound ht hmem htrue
  exact ⟨m, List.mem_flatten.2 ⟨ms, hms, hm⟩, hval⟩

/-! ## Values of operators -/

omit ht in
theorem text_inj {i : ℕ} {s u : Text} (h : v i = textValue s) (h' : v i = textValue u) : s = u :=
  textValue_inj (h.symm.trans h')

omit ht in
theorem spec_text {f : TextOp} {us : List SmtValue} {w : SmtValue} (h : Op.Spec (.text f) us w) :
    ∃ vs u, us = vs.map Val.plain ∧ List.Forall₂ Val.IsPlain vs f.params ∧ f.Means vs u ∧
      w = u.plain := by
  cases h with
  | text hvs hm _ => exact ⟨_, _, rfl, hvs, hm, rfl⟩

omit ht in
/-- An operator on one string. -/
theorem spec_text_one {f : TextOp} {a i : ℕ} (hf : f.params = [.string])
    (h : Op.Spec (.text f) [v a] (v i)) : ∃ (s : Text) (u : Val), v a = textValue s ∧
      f.Means [.text s] u ∧ v i = u.plain := by
  obtain ⟨vs, u, hus, hvs, hm, hw⟩ := spec_text h
  rw [hf] at hvs
  obtain ⟨_, rfl, h1⟩ := forall₂_one hvs
  obtain ⟨s, rfl, _⟩ := h1.eq_text
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
  exact ⟨s, u, hus, hm, hw⟩

omit ht in
theorem spec_text_int {f : TextOp} {a i : ℕ} (hf : f.params = [.int])
    (h : Op.Spec (.text f) [v a] (v i)) : ∃ (n : ℤ) (u : Val), v a = .Numeral n ∧
      f.Means [.int n] u ∧ v i = u.plain := by
  obtain ⟨vs, u, hus, hvs, hm, hw⟩ := spec_text h
  rw [hf] at hvs
  obtain ⟨_, rfl, h1⟩ := forall₂_one hvs
  obtain ⟨n, rfl⟩ := h1.eq_int
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
  exact ⟨n, u, hus, hm, hw⟩

omit ht in
theorem spec_text_two {f : TextOp} {a b i : ℕ} (hf : f.params = [.string, .string])
    (h : Op.Spec (.text f) [v a, v b] (v i)) : ∃ (s u : Text) (w : Val), v a = textValue s ∧
      v b = textValue u ∧ f.Means [.text s, .text u] w ∧ v i = w.plain := by
  obtain ⟨vs, w, hus, hvs, hm, hw⟩ := spec_text h
  rw [hf] at hvs
  obtain ⟨_, _, rfl, h1, h2⟩ := forall₂_two hvs
  obtain ⟨s, rfl, _⟩ := h1.eq_text
  obtain ⟨u, rfl, _⟩ := h2.eq_text
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
  exact ⟨s, u, w, hus.1, hus.2, hm, hw⟩

omit ht in
theorem spec_text_three {f : TextOp} {a b c i : ℕ} (hf : f.params = [.string, .string, .string])
    (h : Op.Spec (.text f) [v a, v b, v c] (v i)) : ∃ (s u x : Text) (w : Val), v a = textValue s ∧
      v b = textValue u ∧ v c = textValue x ∧ f.Means [.text s, .text u, .text x] w ∧ v i = w.plain := by
  obtain ⟨vs, w, hus, hvs, hm, hw⟩ := spec_text h
  rw [hf] at hvs
  obtain ⟨_, _, _, rfl, h1, h2, h3⟩ := forall₂_three hvs
  obtain ⟨s, rfl, _⟩ := h1.eq_text
  obtain ⟨u, rfl, _⟩ := h2.eq_text
  obtain ⟨x, rfl, _⟩ := h3.eq_text
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
  exact ⟨s, u, x, w, hus.1, hus.2.1, hus.2.2, hm, hw⟩

theorem of_literal {i : ℕ} {s : Text} (h : t.node i = some ⟨.text (.literal s), []⟩) :
    v i = textValue s := by
  obtain ⟨vs, u, hus, _, hm, hw⟩ := spec_text (ht.node _ _ h)
  obtain rfl := List.map_eq_nil_iff.1 hus.symm
  cases hm with | value h => obtain rfl := Option.some.inj h; exact hw

theorem of_length {i a : ℕ} (h : t.node i = some ⟨.text .length, [a]⟩) :
    ∃ s : Text, v a = textValue s ∧ v i = .Numeral s.length := by
  obtain ⟨s, u, ha, hm, hi⟩ := spec_text_one rfl (ht.node _ _ h)
  cases hm with | value h => obtain rfl := Option.some.inj h; exact ⟨s, ha, hi⟩

theorem of_append {i a b : ℕ} (h : t.node i = some ⟨.text .append, [a, b]⟩) :
    ∃ s u : Text, v a = textValue s ∧ v b = textValue u ∧ v i = textValue (s ++ u) := by
  obtain ⟨s, u, w, ha, hb, hm, hi⟩ := spec_text_two rfl (ht.node _ _ h)
  cases hm with | value h => obtain rfl := Option.some.inj h; exact ⟨s, u, ha, hb, hi⟩

theorem of_contains {i a b : ℕ} (h : t.node i = some ⟨.text .contains, [a, b]⟩) :
    ∃ s u : Text, v a = textValue s ∧ v b = textValue u ∧ v i = .Boolean (s.contains u) := by
  obtain ⟨s, u, w, ha, hb, hm, hi⟩ := spec_text_two rfl (ht.node _ _ h)
  cases hm with | value h => obtain rfl := Option.some.inj h; exact ⟨s, u, ha, hb, hi⟩

theorem of_difference {i a b : ℕ} (h : t.node i = some ⟨.text .difference, [a, b]⟩) :
    ∃ (s u : Text) (d : ℤ), v a = textValue s ∧ v b = textValue u ∧ v i = .Numeral d ∧
      (s ≠ u → 0 ≤ d ∧ s[d.toNat]? ≠ u[d.toNat]?) := by
  obtain ⟨s, u, w, ha, hb, hm, hi⟩ := spec_text_two rfl (ht.node _ _ h)
  cases hm with
  | value h => simp [TextOp.value] at h
  | difference h => exact ⟨s, u, _, ha, hb, hi, h⟩

theorem of_substr {i a b c : ℕ} (h : t.node i = some ⟨.text .substr, [a, b, c]⟩) :
    ∃ (s : Text) (j n : ℤ), v a = textValue s ∧ v b = .Numeral j ∧ v c = .Numeral n ∧
      v i = textValue (s.substr j n) := by
  obtain ⟨vs, w, hus, hvs, hm, hw⟩ := spec_text (ht.node _ _ h)
  obtain ⟨_, _, _, rfl, h1, h2, h3⟩ := forall₂_three hvs
  obtain ⟨s, rfl, _⟩ := h1.eq_text
  obtain ⟨j, rfl⟩ := h2.eq_int
  obtain ⟨n, rfl⟩ := h3.eq_int
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
  cases hm with | value h => obtain rfl := Option.some.inj h; exact ⟨s, j, n, hus.1, hus.2.1, hus.2.2, hw⟩

theorem of_indexOf {i a b c : ℕ} (h : t.node i = some ⟨.text .indexOf, [a, b, c]⟩) :
    ∃ (s u : Text) (j : ℤ), v a = textValue s ∧ v b = textValue u ∧ v c = .Numeral j ∧
      v i = .Numeral (s.indexOf u j) := by
  obtain ⟨vs, w, hus, hvs, hm, hw⟩ := spec_text (ht.node _ _ h)
  obtain ⟨_, _, _, rfl, h1, h2, h3⟩ := forall₂_three hvs
  obtain ⟨s, rfl, _⟩ := h1.eq_text
  obtain ⟨u, rfl, _⟩ := h2.eq_text
  obtain ⟨j, rfl⟩ := h3.eq_int
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
  cases hm with | value h => obtain rfl := Option.some.inj h; exact ⟨s, u, j, hus.1, hus.2.1, hus.2.2, hw⟩

theorem of_replace {i a b c : ℕ} (h : t.node i = some ⟨.text .replace, [a, b, c]⟩) :
    ∃ s u w : Text, v a = textValue s ∧ v b = textValue u ∧ v c = textValue w ∧
      v i = textValue (s.replace u w) := by
  obtain ⟨s, u, x, w, ha, hb, hc, hm, hi⟩ := spec_text_three rfl (ht.node _ _ h)
  cases hm with | value h => obtain rfl := Option.some.inj h; exact ⟨s, u, x, ha, hb, hc, hi⟩

theorem of_replaceAll {i a b c : ℕ} (h : t.node i = some ⟨.text .replaceAll, [a, b, c]⟩) :
    ∃ s u w : Text, v a = textValue s ∧ v b = textValue u ∧ v c = textValue w ∧
      v i = textValue (s.replaceAll u w) := by
  obtain ⟨s, u, x, w, ha, hb, hc, hm, hi⟩ := spec_text_three rfl (ht.node _ _ h)
  cases hm with | value h => obtain rfl := Option.some.inj h; exact ⟨s, u, x, ha, hb, hc, hi⟩

theorem of_toCode {i a : ℕ} (h : t.node i = some ⟨.text .toCode, [a]⟩) :
    ∃ s : Text, v a = textValue s ∧ v i = .Numeral s.toCode := by
  obtain ⟨s, u, ha, hm, hi⟩ := spec_text_one rfl (ht.node _ _ h)
  cases hm with | value h => obtain rfl := Option.some.inj h; exact ⟨s, ha, hi⟩

theorem of_toInt {i a : ℕ} (h : t.node i = some ⟨.text .toInt, [a]⟩) :
    ∃ s : Text, v a = textValue s ∧ v i = .Numeral s.toInt := by
  obtain ⟨s, u, ha, hm, hi⟩ := spec_text_one rfl (ht.node _ _ h)
  cases hm with | value h => obtain rfl := Option.some.inj h; exact ⟨s, ha, hi⟩

theorem of_member {i a : ℕ} {r : Regex} (h : t.node i = some ⟨.text (.member r), [a]⟩) :
    ∃ s : Text, v a = textValue s ∧ v i = .Boolean (r.accepts s) := by
  obtain ⟨s, u, ha, hm, hi⟩ := spec_text_one rfl (ht.node _ _ h)
  cases hm with | value h =>
  obtain rfl := Option.some.inj h
  exact ⟨s, ha, by rw [← Regex.fits_eq (ht.valid _ _ ha)]; exact hi⟩

theorem of_ofCode {i a : ℕ} (h : t.node i = some ⟨.text .ofCode, [a]⟩) :
    ∃ n : ℤ, v a = .Numeral n ∧ v i = textValue (.ofCode n) := by
  obtain ⟨s, u, ha, hm, hi⟩ := spec_text_int rfl (ht.node _ _ h)
  cases hm with | value h => obtain rfl := Option.some.inj h; exact ⟨s, ha, hi⟩

theorem of_ofInt {i a : ℕ} (h : t.node i = some ⟨.text .ofInt, [a]⟩) :
    ∃ n : ℤ, v a = .Numeral n ∧ v i = textValue (.ofInt n) := by
  obtain ⟨s, u, ha, hm, hi⟩ := spec_text_int rfl (ht.node _ _ h)
  cases hm with | value h => obtain rfl := Option.some.inj h; exact ⟨s, ha, hi⟩

theorem of_eq {e a b : ℕ} (h : t.node e = some ⟨.eq, [a, b]⟩) :
    ∃ x : Bool, v e = .Boolean x ∧ (x = true ↔ v a = v b) := by
  obtain ⟨u, w, x, huw, he, hiff⟩ := spec_eq (ht.node _ _ h)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at huw
  exact ⟨x, he, by rw [huw.1, huw.2]; exact hiff⟩

/-- What an equation between strings says. -/
theorem of_equates {e a b : ℕ} {s u : Text} (h : equates t e a b = true) (ha : v a = textValue s)
    (hb : v b = textValue u) : (v e = .Boolean true ∧ s = u) ∨ v e = .Boolean false ∧ s ≠ u := by
  have key : ∀ {x y : ℕ} {p q : Text}, t.node e = some ⟨.eq, [x, y]⟩ → v x = textValue p →
      v y = textValue q → (v e = .Boolean true ∧ p = q) ∨ v e = .Boolean false ∧ p ≠ q := by
    intro x y p q h hx hy
    obtain ⟨b, he, hiff⟩ := of_eq ht h
    rw [hx, hy] at hiff
    cases b with
    | true => exact .inl ⟨he, textValue_inj (hiff.1 rfl)⟩
    | false => exact .inr ⟨he, fun h => by simpa using hiff.2 (by rw [h])⟩
  simp only [equates, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact key h ha hb
  · rcases key h hb ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, h2.symm⟩
    · exact .inr ⟨h1, h2.symm⟩

theorem of_isPart {m s : ℕ} {i u : Linear} {x : Text} (h : isPart t m s i u = true)
    (hs : v s = textValue x) :
    v m = textValue (x.substr (i.eval (numOf v)) (u.eval (numOf v))) := by
  unfold isPart at h
  split at h
  · next s' j n hm =>
    obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true h
    obtain ⟨x', j', n', hs', hj, hn, hm⟩ := of_substr ht hm
    obtain rfl := text_inj hs hs'
    rw [hm, ht.linear, ht.linear, numOf_numeral hj, numOf_numeral hn]
  · simp at h

/-- The value of a length, for a string that is known. -/
theorem length_eq {i : ℕ} {x : Linear} {s : Text} (h : t.length i = some x) (hs : v i = textValue s) :
    x.eval (numOf v) = s.length := by
  obtain ⟨u, hu, hx⟩ := ht.length i x h
  rw [hx, text_inj hu hs]

theorem linear_eq {i : ℕ} {n : ℤ} (h : v i = .Numeral n) : (t.linear i).eval (numOf v) = n := by
  rw [ht.linear, numOf_numeral h]

/-! ## What the operators mean -/

omit ht in
theorem all_nil : ∀ c ∈ ([] : List Clause), Clause.True v c := by simp

omit ht in
theorem no_clauses : (∀ c ∈ ([] : List Clause), Clause.True v c) ↔ True := by simp

omit ht in
theorem all_cons {c : Clause} {cs : List Clause} :
    (∀ d ∈ c :: cs, Clause.True v d) ↔ Clause.True v c ∧ ∀ d ∈ cs, Clause.True v d := by simp

omit ht in
theorem all_append {cs ds : List Clause} : (∀ d ∈ cs ++ ds, Clause.True v d) ↔
    (∀ d ∈ cs, Clause.True v d) ∧ ∀ d ∈ ds, Clause.True v d := by
  simp only [List.mem_append, or_imp, forall_and]

omit ht in
theorem all_both {x y : Linear} {rest : Clause} : (∀ d ∈ both x y rest, Clause.True v d) ↔
    x.eval (numOf v) = y.eval (numOf v) ∨ Clause.True v rest := by
  simp only [both, all_cons, true_cons, true_le]
  constructor
  · rintro ⟨h1 | h1, h2 | h2, _⟩
    · exact .inl (le_antisymm h1 h2)
    all_goals exact .inr (by assumption)
  · rintro (h | h)
    · exact ⟨.inl h.le, .inl h.ge, all_nil⟩
    · exact ⟨.inr h, .inr h, all_nil⟩

/-- Say what the literals of the clauses say. -/
macro "clauses" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [all_cons, no_clauses, all_append, all_both, true_cons, true_nil, true_append, true_is,
    true_le, true_lt, true_negative, true_atMost, true_atLeast, Linear.eval_add, Linear.eval_const,
    Linear.eval_sub, Linear.eval_scale, Linear.eval_term, or_false, and_true, $ls,*])

theorem length_sound {n : ℕ} : ∀ c ∈ clausesOf t (.length n), Clause.True v c := by
  simp only [clausesOf]
  split
  · next r hn =>
    split
    · next x hx =>
      obtain ⟨s, hr, hn⟩ := of_length ht hn
      clauses [length_eq ht hx hr, numOf_numeral hn]
    · exact all_nil
  · exact all_nil

theorem equal_sound {e : ℕ} : ∀ c ∈ clausesOf t (.equal e), Clause.True v c := by
  simp only [clausesOf]
  split
  · next a b he =>
    split
    · next x y hx hy =>
      obtain ⟨s, hs, hx⟩ := ht.length _ _ hx
      obtain ⟨u, hu, hy⟩ := ht.length _ _ hy
      obtain ⟨z, he, hz⟩ := of_eq ht he
      clauses [hx, hy, he]
      cases z with
      | false => exact .inr rfl
      | true =>
        have := hz.1 rfl
        rw [hs, hu] at this
        rw [textValue_inj this]
        exact .inl rfl
    · exact all_nil
  · exact all_nil

theorem branch_sound {r : ℕ} : ∀ c ∈ clausesOf t (.branch r), Clause.True v c := by
  simp only [clausesOf]
  split
  · next c a b hr =>
    split
    · next x y z hx hy hz =>
      obtain ⟨p, hp, hx⟩ := ht.length _ _ hx
      obtain ⟨q, hq, hy⟩ := ht.length _ _ hy
      obtain ⟨w, hw, hz⟩ := ht.length _ _ hz
      obtain ⟨b', u, u', hc, hr⟩ := spec_ite (ht.node _ _ hr)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hc
      clauses [hx, hy, hz, hc.1]
      cases b' with
      | false =>
        refine ⟨.inr rfl, .inl ?_⟩
        rw [hr, ← hc.2.2, hw] at hp
        rw [textValue_inj hp]
      | true =>
        refine ⟨.inl ?_, .inr rfl⟩
        rw [hr, ← hc.2.1, hq] at hp
        rw [textValue_inj hp]
    · exact all_nil
  · exact all_nil

theorem part_sound {r : ℕ} : ∀ c ∈ clausesOf t (.part r), Clause.True v c := by
  simp only [clausesOf]
  split
  · next a i n hr =>
    split
    · next x y hx hy =>
      obtain ⟨s, j, m, hs, hi, hn, hr⟩ := of_substr ht hr
      have hlen := Text.length_substr s j m
      clauses [length_eq ht hx hr, length_eq ht hy hs, linear_eq ht hi, linear_eq ht hn]
      split at hlen <;> omega
    · exact all_nil
  · exact all_nil

theorem found_sound {r m e : ℕ} : ∀ c ∈ clausesOf t (.found r m e), Clause.True v c := by
  simp only [clausesOf]
  split
  · next a b i hr =>
    split
    · next x y hx hy =>
      obtain ⟨s, u, j, hs, hu, hi, hr⟩ := of_indexOf ht hr
      have hfound := @Text.indexOf_found s u j
      rw [all_append]
      constructor
      · clauses [length_eq ht hx hs, length_eq ht hy hu, linear_eq ht hi, linear_eq ht hr]
        omega
      · split
        · next h =>
          rw [Bool.and_eq_true] at h
          have hm := of_isPart ht h.1 hs
          rw [linear_eq ht hr, length_eq ht hy hu] at hm
          clauses [linear_eq ht hr]
          rcases of_equates ht h.2 hm hu with ⟨he, _⟩ | ⟨_, hne⟩
          · exact .inr he
          · refine .inl ?_
            by_contra! h
            exact hne (hfound (by omega)).2.2.2
        · exact all_nil
    · exact all_nil
  · exact all_nil

theorem first_sound {r m e : ℕ} : ∀ c ∈ clausesOf t (.first r m e), Clause.True v c := by
  simp only [clausesOf]
  split
  · next a b i a' j n hr hm =>
    split
    · next x y hx hy =>
      split
      · next h =>
        obtain ⟨rfl, hn, he⟩ := h
        obtain ⟨s, u, i', hs, hu, hi, hr⟩ := of_indexOf ht hr
        obtain ⟨s', j', n', hs', hj, hn', hm⟩ := of_substr ht hm
        obtain rfl := text_inj hs hs'
        have : n' = u.length := by rw [← linear_eq ht hn', hn, length_eq ht hy hu]
        subst this
        have hfirst := @Text.indexOf_first s u i' j'
        clauses [length_eq ht hx hs, length_eq ht hy hu, linear_eq ht hi, linear_eq ht hr, linear_eq ht hj]
        rcases of_equates ht he hm hu with ⟨he, heq⟩ | ⟨he, _⟩
        · simp only [he, SmtValue.Boolean.injEq, Bool.true_eq_false, false_or]
          by_cases h0 : 0 ≤ i' ∧ i' ≤ j' ∧ j' + u.length ≤ s.length
          · have := hfirst h0.1 h0.2.1 h0.2.2 heq
            omega
          · omega
        · exact ⟨.inr (.inl he), .inr (.inl he)⟩
      · exact all_nil
    · exact all_nil
  · exact all_nil

theorem contains_sound {c r : ℕ} : ∀ d ∈ clausesOf t (.contains c r), Clause.True v d := by
  simp only [clausesOf]
  split
  · next a b a' b' i hc hr =>
    split
    · next h =>
      obtain ⟨rfl, rfl, hi0⟩ := h
      obtain ⟨s, u, hs, hu, hc⟩ := of_contains ht hc
      obtain ⟨s', u', i', hs', hu', hi, hr⟩ := of_indexOf ht hr
      obtain rfl := text_inj hs hs'
      obtain rfl := text_inj hu hu'
      have h0 : i' = 0 := by rw [← linear_eq ht hi, hi0]; rfl
      subst h0
      have := @Text.contains_iff s u
      clauses [linear_eq ht hr, hc, SmtValue.Boolean.injEq]
      by_cases h : s.contains u = true
      · exact ⟨.inl h, .inr (this.2 h)⟩
      · refine ⟨.inr ?_, .inl (by simpa using h)⟩
        have := mt this.1 h
        omega
    · exact all_nil
  · exact all_nil

theorem of_isMade {w a b c : ℕ} {x y z : Text} (h : clausesOf.isMade t w a b c = true)
    (ha : v a = textValue x) (hb : v b = textValue y) (hc : v c = textValue z) :
    v w = textValue (x ++ (y ++ z)) := by
  unfold clausesOf.isMade at h
  split at h
  · next a' w' hw =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hw'⟩ := h
    obtain ⟨x', p, hx, hp, hw⟩ := of_append ht hw
    obtain ⟨y', z', hy, hz, hw'⟩ := of_append ht hw'
    rw [hw, text_inj hx ha, text_inj hp hw', text_inj hy hb, text_inj hz hc]
  · simp at h

theorem of_index_zero {k a b i : ℕ} {s u : Text} (hk : t.node k = some ⟨.text .indexOf, [a, b, i]⟩)
    (hi : t.linear i = {}) (hs : v a = textValue s) (hu : v b = textValue u) :
    v k = .Numeral (s.indexOf u 0) := by
  obtain ⟨s', u', i', hs', hu', hi', hk⟩ := of_indexOf ht hk
  obtain rfl := text_inj hs hs'
  obtain rfl := text_inj hu hu'
  have h0 : i' = 0 := by rw [← linear_eq ht hi', hi]; rfl
  rw [hk, h0]

theorem replace_sound {r k same other before after : ℕ} :
    ∀ c ∈ clausesOf t (.replace r k same other before after), Clause.True v c := by
  simp only [clausesOf]
  split
  · next a b c a' b' i hr hk =>
    split
    · next x y r' w hx hy ho =>
      split
      · next h =>
        obtain ⟨rfl, rfl, hi, hsame, rfl, hbefore, hafter, hmade⟩ := h
        obtain ⟨s, u, z, hs, hu, hz, hr⟩ := of_replace ht hr
        have hk := of_index_zero ht hk hi hs hu
        have hbefore := of_isPart ht hbefore hs
        have hafter := of_isPart ht hafter hs
        have hw := of_isMade ht hmade hbefore hz hafter
        have ho : equates t other r' w = true := by simp [equates, ho]
        clauses [linear_eq ht hk]
        by_cases h0 : 0 ≤ s.indexOf u 0
        · refine ⟨.inl h0, .inr ?_⟩
          rcases of_equates ht ho hr hw with ⟨h, _⟩ | ⟨_, hne⟩
          · exact h
          · refine absurd ?_ hne
            rw [Text.replace_of_nonneg h0]
            simp only [Linear.eval_sub, Linear.eval_add, linear_eq ht hk, length_eq ht hx hs,
              length_eq ht hy hu]
            rfl
        · refine ⟨.inr ?_, .inl (by omega)⟩
          rcases of_equates ht hsame hr hs with ⟨h, _⟩ | ⟨_, hne⟩
          · exact h
          · exact absurd (Text.replace_of_neg (by omega)) hne
      · exact all_nil
    · exact all_nil
  · exact all_nil

theorem replaceAll_sound {r k same : ℕ} :
    ∀ c ∈ clausesOf t (.replaceAll r k same), Clause.True v c := by
  simp only [clausesOf]
  split
  · next a b c a' b' i hr hk =>
    split
    · next y hy =>
      split
      · next h =>
        obtain ⟨rfl, rfl, hi, hsame⟩ := h
        obtain ⟨s, u, z, hs, hu, hz, hr⟩ := of_replaceAll ht hr
        have hk := of_index_zero ht hk hi hs hu
        clauses [linear_eq ht hk, length_eq ht hy hu]
        rcases of_equates ht hsame hr hs with ⟨h, _⟩ | ⟨_, hne⟩
        · exact ⟨.inr h, .inr h⟩
        · refine ⟨.inl ?_, .inl ?_⟩ <;> by_contra! h
          · exact hne (Text.replaceAll_of_neg h)
          · have : u = [] := List.length_eq_zero_iff.1 (by omega)
            exact hne (by rw [this]; rfl)
      · exact all_nil
    · exact all_nil
  · exact all_nil

theorem next_sound {r k other before rest : ℕ} :
    ∀ c ∈ clausesOf t (.next r k other before rest), Clause.True v c := by
  simp only [clausesOf]
  split
  · next a b c a' b' i after b'' c' hr hk hrest =>
    split
    · next x y r' w hx hy ho =>
      split
      · next h =>
        obtain ⟨rfl, rfl, rfl, rfl, hi, rfl, hbefore, hafter, hmade⟩ := h
        obtain ⟨s, u, z, hs, hu, hz, hr⟩ := of_replaceAll ht hr
        have hk := of_index_zero ht hk hi hs hu
        have hbefore := of_isPart ht hbefore hs
        have hafter := of_isPart ht hafter hs
        obtain ⟨p, u', z', hp, hu', hz', hrest⟩ := of_replaceAll ht hrest
        obtain rfl := text_inj hu hu'
        obtain rfl := text_inj hz hz'
        obtain rfl := text_inj hafter hp
        have hw := of_isMade ht hmade hbefore hz hrest
        have ho : equates t other r' w = true := by simp [equates, ho]
        clauses [linear_eq ht hk, length_eq ht hy hu]
        by_cases h0 : 0 ≤ s.indexOf u 0 ∧ u ≠ []
        · refine .inr (.inr ?_)
          rcases of_equates ht ho hr hw with ⟨h, _⟩ | ⟨_, hne⟩
          · exact h
          · refine absurd ?_ hne
            rw [Text.replaceAll_of_nonneg h0.2 h0.1]
            simp only [Linear.eval_sub, Linear.eval_add, linear_eq ht hk, length_eq ht hx hs,
              length_eq ht hy hu]
            rfl
        · rw [not_and_or, not_not] at h0
          rcases h0 with h0 | rfl
          · exact .inl (by omega)
          · exact .inr (.inl le_rfl)
      · exact all_nil
    · exact all_nil
  · exact all_nil

theorem code_sound {r e : ℕ} : ∀ c ∈ clausesOf t (.code r e), Clause.True v c := by
  simp only [clausesOf]
  split
  · next a hr =>
    split
    · next x hx =>
      obtain ⟨s, hs, hr'⟩ := of_toCode ht hr
      have hcases := Text.toCode_cases (ht.valid _ _ hs)
      rw [all_append]
      constructor
      · clauses [linear_eq ht hr', length_eq ht hx hs]
        omega
      · split
        · next c s' he =>
          split
          · next h =>
            obtain ⟨rfl, hc⟩ := h
            obtain ⟨n, hn, hc⟩ := of_ofCode ht hc
            obtain rfl := SmtValue.Numeral.inj (hr'.symm.trans hn)
            have he : equates t e c s' = true := by simp [equates, he]
            clauses [linear_eq ht hr']
            rcases of_equates ht he hc hs with ⟨h, _⟩ | ⟨_, hne⟩
            · exact .inr h
            · refine .inl ?_
              by_contra! h
              exact hne (Text.ofCode_toCode (ht.valid _ _ hs) (by omega))
          · exact all_nil
        · exact all_nil
    · exact all_nil
  · exact all_nil

theorem character_sound {r c : ℕ} : ∀ d ∈ clausesOf t (.character r c), Clause.True v d := by
  simp only [clausesOf]
  split
  · next n hr =>
    split
    · next x hx =>
      obtain ⟨m, hm, hr⟩ := of_ofCode ht hr
      have hcases := Text.ofCode_cases m
      rw [all_append]
      constructor
      · clauses [linear_eq ht hm, length_eq ht hx hr]
        omega
      · split
        · next hc =>
          obtain ⟨s, hs, hc⟩ := of_toCode ht hc
          obtain rfl := text_inj hr hs
          clauses [linear_eq ht hm, numOf_numeral hc]
          omega
        · exact all_nil
    · exact all_nil
  · exact all_nil

/-! ### Numbers -/

omit ht in
theorem mem_digits {s : Text} (hs : s.valid = true) : digits.accepts s = true ↔ s.IsDigits := by
  rw [Regex.accepts_iff hs, digits, Regex.mem_append]
  have hstar : ∀ {w : Text}, w ∈ (Regex.star (.range 48 57)).language ↔ w.all Text.isDigit = true :=
    fun {w} => by
      simp only [Regex.language, List.all_eq_true]
      constructor
      · rintro ⟨ws, rfl, hws⟩ c hc
        obtain ⟨u, hu, hc⟩ := List.mem_flatten.1 hc
        obtain ⟨d, rfl, h1, h2, _⟩ := Regex.mem_range.1 (hws u hu)
        obtain rfl := List.mem_singleton.1 hc
        simp [Text.isDigit, h1, h2]
      · intro h
        refine ⟨w.map ([·]), by simp [← List.flatMap_def], fun u hu => ?_⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hu
        have := h c hc
        simp only [Text.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
        exact Regex.mem_range.2 ⟨c, rfl, this.1, this.2, this.2.trans (by decide)⟩
  constructor
  · rintro ⟨u, hu, w, hw, rfl⟩
    obtain ⟨c, rfl, h1, h2, _⟩ := Regex.mem_range.1 hu
    refine ⟨by simp, ?_⟩
    rw [List.all_append, hstar.1 hw]
    simp [Text.isDigit, h1, h2]
  · rintro ⟨hne, hall⟩
    obtain ⟨c, w, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hc := hall.1
    simp only [Text.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨[c], Regex.mem_range.2 ⟨c, rfl, hc.1, hc.2, hc.2.trans (by decide)⟩, w, hstar.2 hall.2, rfl⟩

omit ht in
theorem mem_numeral {n : ℤ} (h : 0 ≤ n) : numeral.accepts (.ofInt n) = true := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [Regex.accepts_iff (Text.valid_ofInt _), numeral, Regex.mem_union]
  rcases Text.ofInt_head m with h | ⟨c, s, h, hc⟩
  · exact .inl (by rw [h]; exact Regex.mem_text.2 ⟨rfl, by decide⟩)
  · right
    have hdigits := (mem_digits (Text.valid_ofInt (m : ℤ))).2 (Text.isDigits_ofInt m)
    rw [Regex.accepts_iff (Text.valid_ofInt _), h, digits, Regex.mem_append] at hdigits
    obtain ⟨u, hu, w, hw, huw⟩ := hdigits
    obtain ⟨d, rfl, _, h2, h3⟩ := Regex.mem_range.1 hu
    obtain ⟨rfl, rfl⟩ := List.cons.inj huw
    rw [h]
    exact Regex.mem_append.2 ⟨_, Regex.mem_range.2 ⟨_, rfl, hc, h2, h3⟩, w, hw, rfl⟩

theorem number_sound {r m : ℕ} : ∀ c ∈ clausesOf t (.number r m), Clause.True v c := by
  simp only [clausesOf]
  split
  · next a e a' hr hm =>
    split
    · next x hx =>
      split
      · next h =>
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨s, hs, hr⟩ := of_toInt ht hr
        obtain ⟨s', hs', hm⟩ := of_member ht hm
        obtain rfl := text_inj hs hs'
        have hiff := (mem_digits (ht.valid _ _ hs)).trans Text.toInt_nonneg.symm
        clauses [linear_eq ht hr, length_eq ht hx hs, hm, SmtValue.Boolean.injEq]
        by_cases h : 0 ≤ s.toInt
        · have : 0 < s.length := List.length_pos_iff.2 (Text.toInt_nonneg.1 h).1
          exact ⟨.inl (hiff.2 h), .inr h, .inr (by omega)⟩
        · exact ⟨.inr (by omega), .inl (by simpa using mt hiff.1 h), .inl (by omega)⟩
      · exact all_nil
    · exact all_nil
  · exact all_nil

theorem digit_sound {r c : ℕ} : ∀ d ∈ clausesOf t (.digit r c), Clause.True v d := by
  simp only [clausesOf]
  split
  · next a a' hr hc =>
    split
    · next x hx =>
      split
      · next h =>
        subst h
        obtain ⟨s, hs, hr⟩ := of_toInt ht hr
        obtain ⟨s', hs', hc⟩ := of_toCode ht hc
        obtain rfl := text_inj hs hs'
        clauses [linear_eq ht hr, linear_eq ht hc, length_eq ht hx hs]
        rcases Text.toCode_cases (ht.valid _ _ hs) with ⟨h1, h2, _, h4⟩ | ⟨h1, _⟩
        · have := Text.toInt_single s.toCode.toNat
          rw [← h4] at this
          omega
        · omega
      · exact all_nil
    · exact all_nil
  · exact all_nil

theorem decimal_sound {r h l : ℕ} : ∀ d ∈ clausesOf t (.decimal r h l), Clause.True v d := by
  simp only [clausesOf]
  split
  · next a b c hr hh hl =>
    split
    · next x hx =>
      split
      · next hparts =>
        obtain ⟨s, hs, hr⟩ := of_toInt ht hr
        obtain ⟨p, hp, hh⟩ := of_toInt ht hh
        obtain ⟨q, hq, hl⟩ := of_toInt ht hl
        have hp' := of_isPart ht hparts.1 hs
        have hq' := of_isPart ht hparts.2 hs
        rw [Linear.eval_add, length_eq ht hx hs, Linear.eval_const, Linear.eval_const] at hp' hq'
        obtain rfl := text_inj hp' hp
        obtain rfl := text_inj hq' hq
        clauses [linear_eq ht hr, linear_eq ht hh, linear_eq ht hl, length_eq ht hx hs]
        rcases List.eq_nil_or_concat s with rfl | ⟨w, c, rfl⟩
        · simp [Text.substr, Text.toInt]
        have hlen : ((w ++ [c]).length : ℤ) + -1 = w.length := by simp
        simp only [List.concat_eq_append] at *
        have h1 : Text.substr (w ++ [c]) 0 (((w ++ [c]).length : ℤ) + -1) = w := by
          rw [hlen, Text.substr_before, Int.toNat_natCast, List.take_left' rfl]
        have h2 : Text.substr (w ++ [c]) (((w ++ [c]).length : ℤ) + -1) 1 = [c] := by
          rw [hlen, Text.substr_of_nonneg (by omega), Int.toNat_natCast, List.drop_left' rfl]
          rfl
        rw [h1, h2]
        by_cases hw : w = []
        · subst hw
          simp only [List.nil_append, List.length_singleton]
          have : Text.toInt [] = -1 := rfl
          rw [this]
          omega
        · obtain ⟨hiff, hval⟩ := Text.toInt_snoc (c := c) hw
          have : 0 < w.length := List.length_pos_iff.2 hw
          refine ⟨?_, ?_, ?_⟩
          · by_cases h0 : 0 ≤ Text.toInt w ∧ 0 ≤ Text.toInt [c]
            · exact .inl (hval h0.1 h0.2)
            · omega
          · omega
          · omega
      · exact all_nil
    · exact all_nil
  · exact all_nil

theorem short_sound {r k : ℕ} : ∀ d ∈ clausesOf t (.short r k), Clause.True v d := by
  simp only [clausesOf]
  split
  · next a hr =>
    split
    · next x hx =>
      obtain ⟨s, hs, hr⟩ := of_toInt ht hr
      clauses [linear_eq ht hr, length_eq ht hx hs]
      by_cases h : s.length ≤ k
      · have h1 := @Text.toInt_lt s
        have h2 : (10 : ℤ) ^ s.length ≤ 10 ^ k := pow_le_pow_right₀ (by omega) h
        have h3 : 0 < 10 ^ k := Nat.pow_pos (by omega)
        have h4 : ((10 ^ k - 1 : ℕ) : ℤ) = 10 ^ k - 1 := by
          rw [Nat.cast_sub h3]; push_cast; ring
        rw [h4]
        exact .inr (by omega)
      · exact .inl (by omega)
    · exact all_nil
  · exact all_nil

theorem numeral_sound {r m n : ℕ} : ∀ d ∈ clausesOf t (.numeral r m n), Clause.True v d := by
  simp only [clausesOf]
  split
  · next a hr =>
    split
    · next x hx =>
      obtain ⟨k, hk, hr⟩ := of_ofInt ht hr
      rw [all_append, all_append]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · clauses [linear_eq ht hk, length_eq ht hx hr]
        by_cases h : 0 ≤ k
        · have := Text.length_ofInt_pos h
          omega
        · have : (Text.ofInt k).length = 0 := by rw [Text.ofInt, ite_eq_left (by omega)]; rfl
          omega
      · split
        · next hm =>
          obtain ⟨s, hs, hm⟩ := of_member ht hm
          obtain rfl := text_inj hr hs
          clauses [linear_eq ht hk, hm, SmtValue.Boolean.injEq]
          by_cases h : 0 ≤ k
          · exact .inr (mem_numeral h)
          · exact .inl (by omega)
        · exact all_nil
      · split
        · next hn =>
          obtain ⟨s, hs, hn⟩ := of_toInt ht hn
          obtain rfl := text_inj hr hs
          clauses [linear_eq ht hk, numOf_numeral hn]
          by_cases h : 0 ≤ k
          · exact .inl (Text.toInt_ofInt h)
          · exact .inr (by omega)
        · exact all_nil
    · exact all_nil
  · exact all_nil

theorem long_sound {r k : ℕ} : ∀ d ∈ clausesOf t (.long r k), Clause.True v d := by
  simp only [clausesOf]
  split
  · next a hr =>
    split
    · next x hx =>
      split
      · exact all_nil
      · next h0 =>
        obtain ⟨n, hn, hr⟩ := of_ofInt ht hr
        clauses [linear_eq ht hn, length_eq ht hx hr]
        by_cases h : n < 10 ^ k
        · have := Text.length_ofInt_le (Nat.pos_of_ne_zero h0) h
          exact .inl (by omega)
        · exact .inr (by push_cast; omega)
    · exact all_nil
  · exact all_nil

theorem difference_sound' {e d : ℕ} : ∀ c ∈ clausesOf t (.difference e d), Clause.True v c := by
  simp only [clausesOf]
  split
  · next a b a' b' he hd =>
    split
    · next x y hx hy =>
      split
      · next h =>
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨s, u, n, hs, hu, hd, hne⟩ := of_difference ht hd
        have he : equates t e a' b' = true := by simp [equates, he]
        clauses [linear_eq ht hd, length_eq ht hx hs, length_eq ht hy hu]
        rcases of_equates ht he hs hu with ⟨h, _⟩ | ⟨_, h⟩
        · exact ⟨.inl h, .inl h⟩
        · obtain ⟨h0, hdiff⟩ := hne h
          refine ⟨.inr h0, .inr ?_⟩
          by_contra! hlen
          refine hdiff ?_
          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      · exact all_nil
    · exact all_nil
  · exact all_nil

/-! ### Counting -/

open Classical in
/-- The string that a piece stands for. -/
noncomputable def pieceOf (v : ℕ → SmtValue) : Text ⊕ ℕ → Text
  | .inl s => s
  | .inr i => if h : ∃ s : Text, v i = textValue s then Classical.choose h else []

omit ht in
theorem pieceOf_eq {i : ℕ} {s : Text} (h : v i = textValue s) : pieceOf v (.inr i) = s := by
  have hex : ∃ s : Text, v i = textValue s := ⟨s, h⟩
  rw [pieceOf, dite_eq_left hex, text_inj (Classical.choose_spec hex) h]

theorem pieces_sound : ∀ (fuel i : ℕ) {s : Text}, v i = textValue s →
    s = (pieces t fuel i).flatMap (pieceOf v)
  | 0, i, s, h => by simp [pieces, pieceOf_eq h]
  | fuel + 1, i, s, h => by
    rw [pieces]
    split
    · next a b hi =>
      obtain ⟨x, y, hx, hy, hi⟩ := of_append ht hi
      obtain rfl := text_inj h hi
      rw [List.flatMap_append, ← pieces_sound fuel a hx, ← pieces_sound fuel b hy]
    · next u hi =>
      obtain rfl := text_inj h (of_literal ht hi)
      simp [pieceOf]
    · simp [pieceOf_eq h]

omit ht in
/-- What adds up over strings is the sum for the literals and for the terms. -/
theorem sum_pieces {f : Text → ℕ} (h0 : f [] = 0) (hf : ∀ x y, f (x ++ y) = f x + f y) :
    ∀ ps : List (Text ⊕ ℕ), f (ps.flatMap (pieceOf v)) =
      f (literalsOf ps) + ((termsOf ps).map fun i => f (pieceOf v (.inr i))).sum
  | [] => by simp [literalsOf, termsOf, h0]
  | .inl s :: ps => by
    change f (s ++ ps.flatMap (pieceOf v)) = f (s ++ literalsOf ps) + ((termsOf ps).map _).sum
    rw [hf, hf, sum_pieces h0 hf ps, Nat.add_assoc]
  | .inr i :: ps => by
    change f (pieceOf v (.inr i) ++ ps.flatMap (pieceOf v)) =
      f (literalsOf ps) + ((i :: termsOf ps).map _).sum
    rw [hf, sum_pieces h0 hf ps, List.map_cons, List.sum_cons]
    omega

omit ht in
theorem differIn_sound {ps qs : List (Text ⊕ ℕ)} {c m n : ℕ} {last : Bool}
    (h : differIn ps qs c last m n = true) : ps.flatMap (pieceOf v) ≠ qs.flatMap (pieceOf v) := by
  intro heq
  simp only [differIn, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hne, hperm⟩, hlen⟩ := h
  have hsum (f : Text → ℕ) := ((List.isPerm_iff.1 hperm).map fun i => f (pieceOf v (.inr i))).sum_eq
  have hcut : (cutAt last m ps).flatMap (pieceOf v) = (cutAt last n qs).flatMap (pieceOf v) := by
    rcases hlen with hlen | ⟨⟨rfl, rfl⟩, rfl⟩
    · have hlen : ((cutAt last m ps).flatMap (pieceOf v)).length = ((cutAt last n qs).flatMap (pieceOf v)).length := by
        rw [sum_pieces rfl fun _ _ => List.length_append, sum_pieces rfl fun _ _ => List.length_append, hlen,
          hsum List.length]
      have hsplit : (ps.take m).flatMap (pieceOf v) ++ (ps.drop m).flatMap (pieceOf v) =
          (qs.take n).flatMap (pieceOf v) ++ (qs.drop n).flatMap (pieceOf v) := by
        rw [← List.flatMap_append, ← List.flatMap_append, List.take_append_drop, List.take_append_drop, heq]
      cases last with
      | true => exact (List.append_inj' hsplit hlen).2
      | false => exact (List.append_inj hsplit hlen).1
    · simpa [cutAt] using heq
  have := congrArg (List.count c) hcut
  rw [sum_pieces List.count_nil fun _ _ => List.count_append, sum_pieces List.count_nil fun _ _ => List.count_append,
    hsum (List.count c)] at this
  omega

theorem count_sound {e c m n : ℕ} {last : Bool} :
    ∀ d ∈ clausesOf t (.count e c last m n), Clause.True v d := by
  simp only [clausesOf]
  split
  · next a b he =>
    split
    · next h =>
      obtain ⟨hsort, h⟩ := h
      obtain ⟨s, hs⟩ := ht.string _ hsort
      obtain ⟨x, he, hx⟩ := of_eq ht he
      clauses [he, SmtValue.Boolean.injEq]
      by_contra hx'
      have hb : v b = textValue s := by rw [← hx.1 (by simpa using hx')]; exact hs
      exact differIn_sound (v := v) h ((pieces_sound ht _ a hs).symm.trans (pieces_sound ht _ b hb))
    · exact all_nil
  · exact all_nil

/-! ### Terms that are the same -/

omit ht in
theorem replace_same (s u : Text) : s.replace u u = s := by
  unfold Text.replace
  split
  · next k h =>
    obtain ⟨_, hpre, _⟩ := Text.findFrom_some h
    rw [Nat.sub_zero, List.prefix_iff_eq_append] at hpre
    rw [← List.drop_drop, List.append_assoc, hpre, List.take_append_drop]
  · rfl

omit ht in
theorem replace_self (s u : Text) : s.replace s u = u := by
  cases s <;> simp [Text.replace, Text.findFrom]

omit ht in
theorem replace_nil (s u : Text) : s.replace [] u = u ++ s := by
  cases s <;> simp [Text.replace, Text.findFrom]

omit ht in
theorem substr_all (s : Text) : s.substr 0 s.length = s := by
  cases s <;> simp [Text.substr]

theorem sameAs_sound {r : ℕ} (h : sameAs t r ≠ []) : ∃ xs : List Text,
    List.Forall₂ (fun i x => v i = textValue x) (sameAs t r) xs ∧ v r = textValue xs.flatten := by
  unfold sameAs at h ⊢
  dsimp only at h ⊢
  split
  · next a b hr =>
    obtain ⟨x, y, hx, hy, hr⟩ := of_append ht hr
    split
    · next he =>
      obtain rfl := text_inj hx (of_literal ht (by simpa using he))
      exact ⟨[y], .cons hy .nil, by simpa using hr⟩
    · split
      · next he =>
        obtain rfl := text_inj hy (of_literal ht (by simpa using he))
        exact ⟨[x], .cons hx .nil, by simpa using hr⟩
      · simp_all
  · next s u w hr =>
    obtain ⟨x, y, z, hx, hy, hz, hr⟩ := of_replace ht hr
    split
    · next he =>
      subst he
      obtain rfl := text_inj hy hz
      exact ⟨[x], .cons hx .nil, by simpa [replace_same] using hr⟩
    · split
      · next he =>
        subst he
        obtain rfl := text_inj hx hy
        exact ⟨[z], .cons hz .nil, by simpa [replace_self] using hr⟩
      · split
        · next he =>
          obtain rfl := text_inj hy (of_literal ht (by simpa using he))
          exact ⟨[z, x], .cons hz (.cons hx .nil), by simpa [replace_nil] using hr⟩
        · simp_all
  · next s i n hr =>
    obtain ⟨x, j, k, hx, hj, hk, hr⟩ := of_substr ht hr
    split
    · next he =>
      have h1 := linear_eq ht hj
      have h2 := length_eq ht he.2 hx
      rw [he.1] at h1
      rw [linear_eq ht hk] at h2
      obtain rfl : j = 0 := by rw [← h1]; rfl
      exact ⟨[x], .cons hx .nil, by simpa [h2, substr_all] using hr⟩
    · simp_all
  · simp_all

theorem isSame_sound {r w : ℕ} (h : isSame t r w = true) :
    ∃ x : Text, v r = textValue x ∧ v w = textValue x := by
  unfold isSame at h
  split at h
  · next a ha =>
    obtain ⟨xs, hxs, hr⟩ := sameAs_sound ht (r := r) (by simp [ha])
    rw [ha] at hxs
    obtain rfl : a = w := by simpa using h
    cases hxs with | cons hx hn => cases hn; exact ⟨_, by simpa using hr, hx⟩
  · next a b ha =>
    obtain ⟨xs, hxs, hr⟩ := sameAs_sound ht (r := r) (by simp [ha])
    rw [ha] at hxs
    obtain ⟨x, y, hx, hy, hw⟩ := of_append ht (by simpa using h)
    cases hxs with | cons h1 hn => cases hn with | cons h2 hn =>
      cases hn
      obtain rfl := text_inj h1 hx
      obtain rfl := text_inj h2 hy
      exact ⟨_, by simpa using hr, hw⟩
  · split at h
    · next a b hr hw =>
      obtain ⟨m, hm, hr⟩ := of_ofInt ht hr
      obtain ⟨n, hn, hw⟩ := of_ofInt ht hw
      have he : t.linear a = t.linear b := by simpa using h
      have h1 := linear_eq ht hm
      rw [he, linear_eq ht hn] at h1
      exact ⟨_, hr, h1 ▸ hw⟩
    · simp at h

theorem same_sound {r w e : ℕ} : ∀ d ∈ clausesOf t (.same r w e), Clause.True v d := by
  simp only [clausesOf]
  split
  · next h =>
    rw [Bool.and_eq_true] at h
    obtain ⟨x, hr, hw⟩ := isSame_sound ht h.2
    clauses []
    rcases of_equates ht h.1 hr hw with ⟨h, _⟩ | ⟨_, hne⟩
    · exact h
    · exact absurd rfl hne
  · exact all_nil

theorem Meaning.sound (m : Meaning) : ∀ c ∈ clausesOf t m, Clause.True v c := by
  cases m with
  | length => exact length_sound ht
  | equal => exact equal_sound ht
  | branch => exact branch_sound ht
  | part => exact part_sound ht
  | found => exact found_sound ht
  | first => exact first_sound ht
  | contains => exact contains_sound ht
  | replace => exact replace_sound ht
  | replaceAll => exact replaceAll_sound ht
  | next => exact next_sound ht
  | code => exact code_sound ht
  | character => exact character_sound ht
  | number => exact number_sound ht
  | digit => exact digit_sound ht
  | decimal => exact decimal_sound ht
  | short => exact short_sound ht
  | numeral => exact numeral_sound ht
  | long => exact long_sound ht
  | difference => exact difference_sound' ht
  | count => exact count_sound ht
  | same => exact same_sound ht

/-! ## Chains -/

/-- The character at the place is `c`, or something else in the clause holds. -/
def Spot.Right (v : ℕ → SmtValue) (c : ℕ) (p : Spot) : Prop :=
  Clause.True v p.clause ∨ ∃ s : Text, v p.term = textValue s ∧ 0 ≤ p.offset.eval (numOf v) ∧
    s[(p.offset.eval (numOf v)).toNat]? = some c

theorem textAt_eq {i : ℕ} {s : Text} (h : textAt t i = some s) : v i = textValue s := by
  unfold textAt at h
  split at h
  · next hi =>
    obtain rfl := Option.some.inj h
    exact of_literal ht hi
  · simp at h

omit ht in
theorem lt_of_getElem? {s : Text} {k c : ℕ} (h : s[k]? = some c) : k < s.length :=
  (List.getElem?_eq_some_iff.1 h).1

omit ht in
theorem isRunOf_spec {s : Text} {c lo hi k : ℕ} (h : isRunOf s c lo hi = true) (h1 : lo ≤ k)
    (h2 : k ≤ hi) : s[k]? = some c := by
  have := List.all_eq_true.1 h (k - lo) (List.mem_range.2 (by omega))
  rwa [show lo + (k - lo) = k by omega, beq_iff_eq] at this

/-- The only character of a string with a code. -/
theorem of_code {n u : ℕ} (hn : t.node n = some ⟨.text .toCode, [u]⟩) :
    ∃ s : Text, v u = textValue s ∧ v n = .Numeral s.toCode ∧
      (0 ≤ s.toCode → s = [s.toCode.toNat]) := by
  obtain ⟨s, hs, hn⟩ := of_toCode ht hn
  refine ⟨s, hs, hn, fun h => ?_⟩
  rcases Text.toCode_cases (ht.valid _ _ hs) with ⟨_, _, _, h'⟩ | ⟨_, h'⟩
  · exact h'
  · omega

theorem Hop.next_sound {h : Hop} {p q : Spot} {c : ℕ} (hq : h.next t p = some q)
    (hp : p.Right v c) : q.Right v c := by
  cases h with
  | equal e =>
    simp only [Hop.next] at hq
    split at hq
    · next a b he =>
      obtain ⟨x, he, hx⟩ := of_eq ht he
      split at hq
      · next h =>
        obtain rfl := Option.some.inj hq
        simp only [Spot.Right, true_cons, true_is, he, SmtValue.Boolean.injEq]
        rcases hp with hp | ⟨s, hs, hc⟩
        · exact .inl (.inr hp)
        · cases x with
          | false => exact .inl (.inl rfl)
          | true => exact .inr ⟨s, by rw [← hx.1 rfl, h, hs], hc⟩
      · split at hq
        · next h =>
          obtain rfl := Option.some.inj hq
          simp only [Spot.Right, true_cons, true_is, he, SmtValue.Boolean.injEq]
          rcases hp with hp | ⟨s, hs, hc⟩
          · exact .inl (.inr hp)
          · cases x with
            | false => exact .inl (.inl rfl)
            | true => exact .inr ⟨s, by rw [hx.1 rfl, h, hs], hc⟩
        · simp at hq
    · simp at hq
  | first =>
    simp only [Hop.next] at hq
    split at hq
    · next a b hr =>
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hq
      obtain ⟨s, u, ha, hb, hr⟩ := of_append ht hr
      simp only [Spot.Right, true_cons, true_le, length_eq ht hx ha]
      rcases hp with hp | ⟨w, hw, h0, hc⟩
      · exact .inl (.inr hp)
      · obtain rfl := text_inj hr hw
        by_cases hlt : (p.offset.eval (numOf v)).toNat < s.length
        · rw [List.getElem?_append_left hlt] at hc
          exact .inr ⟨s, ha, h0, hc⟩
        · exact .inl (.inl (by omega))
    · simp at hq
  | second =>
    simp only [Hop.next] at hq
    split at hq
    · next a b hr =>
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hq
      obtain ⟨s, u, ha, hb, hr⟩ := of_append ht hr
      simp only [Spot.Right, true_cons, true_lt, Linear.eval_sub, length_eq ht hx ha]
      rcases hp with hp | ⟨w, hw, h0, hc⟩
      · exact .inl (.inr hp)
      · obtain rfl := text_inj hr hw
        by_cases hlt : (p.offset.eval (numOf v)).toNat < s.length
        · exact .inl (.inl (by omega))
        · rw [List.getElem?_append_right (by omega)] at hc
          refine .inr ⟨u, hb, by omega, ?_⟩
          rwa [show (p.offset.eval (numOf v) - s.length).toNat =
            (p.offset.eval (numOf v)).toNat - s.length by omega]
    · simp at hq
  | made r isFirst =>
    simp only [Hop.next] at hq
    split at hq
    · next a b hr =>
      obtain ⟨s, u, ha, hb, hv⟩ := of_append ht hr
      split at hq
      · split at hq
        · next h =>
          subst h
          obtain rfl := Option.some.inj hq
          rcases hp with hp | ⟨w, hw, h0, hc⟩
          · exact .inl hp
          · obtain rfl := text_inj ha hw
            exact .inr ⟨_, hv, h0, by rw [List.getElem?_append_left (lt_of_getElem? hc)]; exact hc⟩
        · simp at hq
      · split at hq
        · next h =>
          subst h
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hq
          rcases hp with hp | ⟨w, hw, h0, hc⟩
          · exact .inl hp
          · obtain rfl := text_inj hb hw
            refine .inr ⟨_, hv, ?_, ?_⟩ <;>
              simp only [Linear.eval_add, length_eq ht hx ha]
            · omega
            · rw [List.getElem?_append_right (by omega), show
                (p.offset.eval (numOf v) + s.length).toNat - s.length =
                  (p.offset.eval (numOf v)).toNat by omega]
              exact hc
        · simp at hq
    · simp at hq
  | whole =>
    simp only [Hop.next] at hq
    split at hq
    · next a i n hr =>
      obtain rfl := Option.some.inj hq
      obtain ⟨s, j, m, hs, hi, _, hr⟩ := of_substr ht hr
      rcases hp with hp | ⟨w, hw, h0, hc⟩
      · exact .inl hp
      · obtain rfl := text_inj hr hw
        rw [Text.getElem?_substr] at hc
        split at hc
        · simp at hc
        · refine .inr ⟨s, hs, ?_, ?_⟩ <;> simp only [Linear.eval_add, linear_eq ht hi]
          · omega
          · rwa [show (p.offset.eval (numOf v) + j).toNat =
              j.toNat + (p.offset.eval (numOf v)).toNat by omega]
    · simp at hq
  | part r =>
    simp only [Hop.next] at hq
    split at hq
    · next a i n hr =>
      split at hq
      · next h =>
        subst h
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hq
        obtain ⟨s, j, m, hs, hi, _, hr⟩ := of_substr ht hr
        have hlen := Text.length_substr s j m
        simp only [Spot.Right, true_cons, true_le, true_negative, Linear.eval_sub, linear_eq ht hi,
          length_eq ht hx hr]
        rcases hp with hp | ⟨w, hw, h0, hc⟩
        · exact .inl (.inr (.inr hp))
        · obtain rfl := text_inj hs hw
          by_cases h1 : 0 ≤ p.offset.eval (numOf v) - j ∧
              p.offset.eval (numOf v) - j < (s.substr j m).length
          · refine .inr ⟨_, hr, h1.1, ?_⟩
            rw [Text.getElem?_substr]
            split at hlen
            · omega
            · rw [ite_eq_right (by omega), show j.toNat + (p.offset.eval (numOf v) - j).toNat =
                (p.offset.eval (numOf v)).toNat by omega]
              exact hc
          · exact .inl (by omega)
      · simp at hq
    · simp at hq
  | same lo hi r k =>
    simp only [Hop.next] at hq
    split at hq
    · next s u hs hu =>
      split at hq
      · next d hd =>
        split at hq
        · next hrun =>
          obtain rfl := Option.some.inj hq
          simp only [Spot.Right, true_cons, true_lt, Linear.eval_const]
          rcases hp with hp | ⟨w, hw, h0, hc⟩
          · exact .inl (.inr (.inr hp))
          · obtain rfl := text_inj (textAt_eq ht hs) hw
            by_cases h1 : lo ≤ (p.offset.eval (numOf v)).toNat ∧ (p.offset.eval (numOf v)).toNat ≤ hi
            · refine .inr ⟨u, textAt_eq ht hu, by omega, ?_⟩
              rw [isRunOf_spec hrun h1.1 h1.2] at hc
              rw [Int.toNat_natCast, hd, hc]
            · exact .inl (by omega)
        · simp at hq
      · simp at hq
    · simp at hq
  | encode lo hi n =>
    simp only [Hop.next] at hq
    split at hq
    · next s u hs hn =>
      split at hq
      · next d hd =>
        split at hq
        · next hrun =>
          obtain rfl := Option.some.inj hq
          obtain ⟨w', hw', hn, hone⟩ := of_code ht hn
          simp only [Spot.Right, true_cons, true_lt, true_atMost, true_atLeast, Linear.eval_const,
            linear_eq ht hn]
          rcases hp with hp | ⟨w, hw, h0, hc⟩
          · exact .inl (.inr (.inr (.inr (.inr hp))))
          · obtain rfl := text_inj (textAt_eq ht hs) hw
            by_cases h1 : lo ≤ (p.offset.eval (numOf v)).toNat ∧
                (p.offset.eval (numOf v)).toNat ≤ hi ∧ w'.toCode = d
            · refine .inr ⟨w', hw', le_rfl, ?_⟩
              rw [isRunOf_spec hrun h1.1 h1.2.1] at hc
              rw [hone (by omega), h1.2.2]
              simpa using hc
            · exact .inl (by omega)
        · simp at hq
      · simp at hq
    · simp at hq
  | decode n r k =>
    simp only [Hop.next] at hq
    split at hq
    · next u s hn hs =>
      split at hq
      · next d hd =>
        split at hq
        · next h =>
          subst h
          obtain rfl := Option.some.inj hq
          obtain ⟨w', hw', hn, hone⟩ := of_code ht hn
          simp only [Spot.Right, true_cons, true_atMost, true_atLeast, Linear.eval_const,
            linear_eq ht hn]
          rcases hp with hp | ⟨w, hw, h0, hc⟩
          · exact .inl (.inr (.inr hp))
          · obtain rfl := text_inj hw' hw
            by_cases h1 : w'.toCode = d
            · refine .inr ⟨s, textAt_eq ht hs, by omega, ?_⟩
              rw [hone (by omega), h1] at hc
              have hlt := lt_of_getElem? hc
              rw [List.length_singleton] at hlt
              rw [show (p.offset.eval (numOf v)).toNat = 0 by omega] at hc
              rw [Int.toNat_natCast, hd]
              simpa using hc
            · exact .inl (by omega)
        · simp at hq
      · simp at hq
    · simp at hq
  | codes n m =>
    simp only [Hop.next] at hq
    split at hq
    · next a b hn hm =>
      split at hq
      · next h =>
        subst h
        obtain rfl := Option.some.inj hq
        obtain ⟨w', hw', hn, hone⟩ := of_code ht hn
        obtain ⟨x', hx', hm, hone'⟩ := of_code ht hm
        simp only [Spot.Right, true_cons, true_atMost, true_lt, linear_eq ht hn, linear_eq ht hm]
        rcases hp with hp | ⟨w, hw, h0, hc⟩
        · exact .inl (.inr (.inr (.inr hp)))
        · obtain rfl := text_inj hw' hw
          by_cases h1 : 0 ≤ w'.toCode ∧ w'.toCode = x'.toCode
          · refine .inr ⟨x', hx', le_rfl, ?_⟩
            rw [hone h1.1] at hc
            have hlt := lt_of_getElem? hc
            rw [List.length_singleton] at hlt
            rw [show (p.offset.eval (numOf v)).toNat = 0 by omega] at hc
            rw [hone' (by omega), ← h1.2]
            simpa using hc
          · exact .inl (by omega)
      · simp at hq
    · simp at hq

theorem Spot.along_sound {c : ℕ} : ∀ {hs : List Hop} {p q : Spot}, Spot.along t p hs = some q →
    p.Right v c → q.Right v c
  | [], p, q, h, hp => by obtain rfl := Option.some.inj h; exact hp
  | h :: hs, p, q, hq, hp => by
    rw [Spot.along] at hq
    split at hq
    · next p' hp' => exact Spot.along_sound hq (Hop.next_sound ht hp' hp)
    · simp at hq

omit ht in
theorem isWithout_spec {s : Text} {c : ℕ} {lo hi : Option ℤ} (h : isWithout s c lo hi = true) {k : ℕ}
    (hk : s[k]? = some c) : (∃ l ∈ lo, (k : ℤ) < l) ∨ ∃ l ∈ hi, l < (k : ℤ) := by
  have := List.all_eq_true.1 h (c, k) (List.mk_mem_zipIdx_iff_getElem?.2 hk)
  simpa [Option.any_eq_true] using this

theorem codes_sound {p : Spot} {value : Linear} {m : ℕ} {upper : Bool} {c : ℕ}
    (hc : value.eval (numOf v) = c) (hp : p.Right v c) :
    ∀ d ∈ Chain.clauses.codes t p value m upper, Clause.True v d := by
  unfold Chain.clauses.codes
  split
  · next s hm =>
    split
    · next x hx =>
      split
      · next h =>
        subst h
        obtain ⟨w, hw, hm⟩ := of_toCode ht hm
        clauses [length_eq ht hx hw]
        rcases hp with hp | ⟨w', hw', h0, hc'⟩
        · exact .inr (.inr hp)
        · obtain rfl := text_inj hw hw'
          have hlt := lt_of_getElem? hc'
          by_cases h2 : 2 ≤ w.length
          · exact .inr (.inl (by omega))
          · rcases Text.toCode_cases (ht.valid _ _ hw) with ⟨_, h1, _, h3⟩ | ⟨h1, _⟩
            · have : w.toCode = c := by
                rw [h3] at hc'
                rw [show (p.offset.eval (numOf v)).toNat = 0 by omega] at hc'
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hc'
                omega
              refine .inl ?_
              split <;> simp only [true_le, linear_eq ht hm, hc, this, le_refl]
            · omega
      · exact all_nil
    · exact all_nil
  · exact all_nil

theorem Chain.sound (c : Chain) : ∀ d ∈ c.clauses t, Clause.True v d := by
  obtain ⟨start, hops, stop⟩ := c
  unfold Chain.clauses
  cases start with
  | literal i k =>
    dsimp only
    split
    · next a ha =>
      obtain ⟨s, hs, hk⟩ := Option.bind_eq_some_iff.1 ha
      split
      · next p hp =>
        have hright : p.Right v a := Spot.along_sound ht hp (.inr ⟨s, textAt_eq ht hs, by
          simp, by simpa using hk⟩)
        split
        · next lo hi =>
          split
          · next u hu =>
            split
            · next hwithout =>
              clauses []
              rcases hright with h | ⟨w, hw, h0, hc⟩
              · exact .inr h
              · obtain rfl := text_inj (textAt_eq ht hu) hw
                left
                rcases isWithout_spec hwithout hc with ⟨l, hl, hlt⟩ | ⟨l, hl, hlt⟩
                · obtain rfl := Option.mem_def.1 hl
                  exact .inl ⟨.lt p.offset { const := l }, by simp, true_lt.2 (by
                    rw [Linear.eval_const]; omega)⟩
                · obtain rfl := Option.mem_def.1 hl
                  exact .inr ⟨.lt { const := l } p.offset, by simp, true_lt.2 (by
                    rw [Linear.eval_const]; omega)⟩
            · exact all_nil
          · exact all_nil
        · exact codes_sound ht (Linear.eval_const _ _) hright
        · exact all_nil
      · exact all_nil
    · exact all_nil
  | code n =>
    dsimp only
    split
    · next a hn =>
      split
      · next p hp =>
        obtain ⟨s, hs, hn, hone⟩ := of_code ht hn
        have hright : p.Right v s.toCode.toNat ∧ (0 ≤ s.toCode ∨ Clause.True v p.clause) := by
          by_cases h0 : 0 ≤ s.toCode
          · refine ⟨Spot.along_sound ht hp (.inr ⟨s, hs, le_rfl, ?_⟩), .inl h0⟩
            conv_lhs => rw [hone h0]
            rfl
          · have hstart : ∀ c, Spot.Right v c { term := a, offset := {}, clause := [.atMost (t.linear n) (-1)] } :=
              fun c => .inl (true_cons.2 (.inl (true_atMost.2 (by rw [linear_eq ht hn]; omega))))
            have hall := fun c => Spot.along_sound ht hp (hstart c)
            refine ⟨hall _, .inr ?_⟩
            rcases hall 0 with h | ⟨w, hw, _, h1⟩
            · exact h
            · rcases hall 1 with h | ⟨w', hw', _, h2⟩
              · exact h
              · obtain rfl := text_inj hw hw'
                simp [h1] at h2
        split
        · next m upper =>
          rcases hright.2 with h0 | h
          · exact codes_sound ht (by rw [linear_eq ht hn]; omega) hright.1
          · intro d hd
            unfold Chain.clauses.codes at hd
            split at hd
            · split at hd
              · split at hd
                · obtain rfl := List.mem_singleton.1 hd
                  exact true_cons.2 (.inr (true_cons.2 (.inr h)))
                · simp at hd
              · simp at hd
            · simp at hd
        · exact all_nil
      · exact all_nil
    · exact all_nil
  | difference e d =>
    dsimp only
    split
    · next a b a' b' he hd =>
      split
      · next h =>
        obtain ⟨rfl, rfl⟩ := h
        split
        · next x p hx hp =>
          split
          · next hb =>
            obtain ⟨s, u, n, hs, hu, hd, hne⟩ := of_difference ht hd
            have he : equates t e a' p.term = true := by simp [equates, he, hb]
            rw [← hb] at hu
            -- The characters are the same if the positions are.
            have key : s.length ≤ n ∨ Clause.True v p.clause ∨ p.offset.eval (numOf v) ≠ n := by
              by_contra! hno
              obtain ⟨h1, h2, h3⟩ := hno
              rcases of_equates ht he hs hu with ⟨h, _⟩ | ⟨_, hsu⟩
              · have hstart : ∀ c, Spot.Right v c { term := a', offset := t.linear d, clause := [.is e true] } :=
                  fun c => .inl (true_cons.2 (.inl h))
                rcases Spot.along_sound ht hp (hstart 0) with h | ⟨w, hw, _, h4⟩
                · exact h2 h
                · rcases Spot.along_sound ht hp (hstart 1) with h | ⟨w', hw', _, h5⟩
                  · exact h2 h
                  · obtain rfl := text_inj hw hw'
                    simp [h4] at h5
              · obtain ⟨h0, hdiff⟩ := hne hsu
                have hlt : n.toNat < s.length := by omega
                have hright := Spot.along_sound (c := s[n.toNat]) ht hp (.inr ⟨s, hs, by
                  rw [linear_eq ht hd]; exact h0, by
                    rw [linear_eq ht hd]; exact List.getElem?_eq_getElem hlt⟩)
                rcases hright with h | ⟨w, hw, _, hc⟩
                · exact h2 h
                · obtain rfl := text_inj hu hw
                  rw [h3] at hc
                  exact hdiff ((List.getElem?_eq_getElem hlt).trans hc.symm)
            split
            · next hoffset =>
              clauses [length_eq ht hx hs, linear_eq ht hd]
              rcases key with h | h | h
              · exact .inl h
              · exact .inr h
              · exact absurd (by rw [hoffset, linear_eq ht hd]) h
            · clauses [length_eq ht hx hs, linear_eq ht hd]
              rcases key with h | h | h
              · exact .inr (.inr (.inl h))
              · exact .inr (.inr (.inr h))
              · omega
          · exact all_nil
        · exact all_nil
      · exact all_nil
    · exact all_nil

/-! ## Regular expressions for strings -/

omit ht in
theorem mem_containing {s u : Text} (hu : u.valid = true) (hs : s.valid = true) :
    u ∈ (containing s).language ↔ u.contains s = true := by
  rw [containing, Regex.mem_append]
  constructor
  · rintro ⟨x, _, y, hy, rfl⟩
    obtain ⟨z, hz, w, _, rfl⟩ := Regex.mem_append.1 hy
    obtain ⟨rfl, _⟩ := Regex.mem_text.1 hz
    rw [← Text.contains_iff]
    have hlen : (x.length : ℤ) + z.length ≤ (x ++ (z ++ w)).length := by
      simp only [List.length_append]; push_cast; omega
    refine (Text.indexOf_first le_rfl (Int.natCast_nonneg x.length) hlen ?_).1
    rw [Text.substr_eq_iff, List.drop_left' rfl]
    exact List.prefix_append _ _
  · intro h
    obtain ⟨_, _, h1, h2⟩ := Text.indexOf_found (Text.contains_iff.2 h)
    have h0 := Text.contains_iff.2 h
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hk] at h2
    obtain ⟨w, hw⟩ := Text.substr_eq_iff.1 h2
    have hsplit : u = u.take k ++ (s ++ w) := by rw [hw, List.take_append_drop]
    have hvalid := hu
    rw [hsplit] at hvalid
    have h3 := Text.valid_append.1 hvalid
    have h4 := Text.valid_append.1 h3.2
    exact ⟨u.take k, Regex.mem_all.2 h3.1, s ++ w,
      Regex.mem_append.2 ⟨s, Regex.mem_text.2 ⟨rfl, hs⟩, w, Regex.mem_all.2 h4.2, rfl⟩, hsplit.symm⟩

theorem factOf_sound {i n : ℕ} {r : Regex} {s : Text} (h : factOf t i n = some r)
    (hs : v i = textValue s) : ∃ b : Bool, v n = .Boolean b ∧ (b = true ↔ s ∈ r.language) := by
  have hvalid := ht.valid _ _ hs
  unfold factOf at h
  split at h
  · next r' j hn =>
    split at h
    · next hj =>
      subst hj
      obtain rfl := Option.some.inj h
      obtain ⟨u, hu, hn⟩ := of_member ht hn
      obtain rfl := text_inj hs hu
      exact ⟨_, hn, Regex.accepts_iff hvalid⟩
    · simp at h
  · next j u hn =>
    split at h
    · next hj =>
      subst hj
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨x, y, hx, hy, hn⟩ := of_contains ht hn
      obtain rfl := text_inj hs hx
      obtain rfl := text_inj (textAt_eq ht hw) hy
      exact ⟨_, hn, (mem_containing hvalid (ht.valid _ _ hy)).symm⟩
    · simp at h
  · next a b hn =>
    obtain ⟨x, hn, hx⟩ := of_eq ht hn
    split at h
    · next ha =>
      subst ha
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨x, hn, hx.trans ?_⟩
      rw [hs, textAt_eq ht hw, Regex.mem_text]
      exact ⟨fun h => ⟨textValue_inj h, hvalid⟩, fun h => by rw [h.1]⟩
    · split at h
      · next hb =>
        subst hb
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
        refine ⟨x, hn, hx.trans ?_⟩
        rw [hs, textAt_eq ht hw, Regex.mem_text]
        exact ⟨fun h => ⟨textValue_inj h.symm, hvalid⟩, fun h => by rw [h.1]⟩
      · simp at h
  · simp at h

omit ht in
theorem mem_loop_char {lo hi : ℕ} {s : Text} (hs : s.valid = true) (hlo : lo ≤ s.length)
    (hhi : s.length ≤ hi) : s ∈ (Regex.mkLoop lo hi .char).language := by
  rw [Regex.mkLoop_language, Regex.mem_loop]
  refine ⟨s.length, hlo, hhi, ?_⟩
  clear hlo hhi
  induction s with
  | nil => exact Language.mem_one _ |>.2 rfl
  | cons c s ih =>
    rw [List.length_cons, pow_succ']
    have := Text.valid_cons.1 hs
    exact Language.mem_mul.2 ⟨[c], Regex.mem_range.2 ⟨c, rfl, Nat.zero_le _, this.1, this.1⟩, s,
      ih this.2, rfl⟩

omit ht in
theorem true_outside {x : Linear} {lo : ℕ} {hi : Option ℕ} {n : ℕ} (hx : x.eval (numOf v) = n) :
    Clause.True v (outside x lo hi) ↔ n < lo ∨ ∃ h, hi = some h ∧ h < n := by
  rw [outside, true_append]
  refine or_congr ?_ ?_
  · split
    · next h => simp [h, true_nil]
    · simp only [true_cons, true_nil, or_false, true_atMost, hx]
      omega
  · cases hi with
    | none => simp [true_nil]
    | some h =>
      simp only [Option.map_some, Option.toList_some, true_cons, true_nil, or_false, true_atLeast, hx,
        Option.some.injEq, exists_eq_left']
      omega

omit ht in
theorem mem_lengthIn {lo : ℕ} {hi : Option ℕ} {s : Text} (hs : s.valid = true)
    (h : lo ≤ s.length) (h' : ∀ n, hi = some n → s.length ≤ n) : s ∈ (lengthIn lo hi).language := by
  cases hi with
  | some n => exact mem_loop_char hs h (h' n rfl)
  | none =>
    rw [lengthIn, Regex.mkAppend_language, ← List.take_append_drop lo s]
    refine Language.mem_mul.2 ⟨_, mem_loop_char (Text.valid_take _ hs) ?_ ?_, _,
      Regex.mem_all.2 (valid_drop _ hs), rfl⟩ <;> rw [List.length_take] <;> omega

omit ht in
/-- A part of the string `s` starts at `j` and has `n` characters. If the clause does not hold, then what is before
the part and what is after it match. -/
theorem Location.elsewhere_sound (p : Location) {s : Text} {i x y : Linear} {j n : ℕ} (hs : s.valid = true)
    (hle : j + n ≤ s.length) (hi : i.eval (numOf v) = j) (hx : x.eval (numOf v) = n)
    (hy : y.eval (numOf v) = s.length) :
    Clause.True v (p.elsewhere i x y) ∨
      s.take j ∈ p.before.language ∧ (s.drop j).drop n ∈ p.after.language := by
  have hbefore := Text.valid_take j hs
  have hafter := valid_drop n (valid_drop j hs)
  cases p with
  | first k =>
    simp only [elsewhere, true_cons, true_nil, or_false, true_lt, Linear.eval_const, hi]
    by_cases h : j = k
    · refine .inr ⟨mem_loop_char hbefore ?_ ?_, Regex.mem_all.2 hafter⟩ <;> rw [List.length_take] <;> omega
    · exact .inl (by omega)
  | last k =>
    simp only [elsewhere, true_cons, true_nil, or_false, true_lt, Linear.eval_add, Linear.eval_const, hi, hx, hy]
    by_cases h : j + n + k = s.length
    · refine .inr ⟨Regex.mem_all.2 hbefore, mem_loop_char hafter ?_ ?_⟩ <;>
        rw [List.length_drop, List.length_drop] <;> omega
    · exact .inl (by omega)
  | inside => exact .inr ⟨Regex.mem_all.2 hbefore, Regex.mem_all.2 hafter⟩

omit ht in
theorem mem_numeralsOf {k : ℕ} {s : Text} (hs : s.valid = true) (h : s.toInt = k) :
    s ∈ (numeralsOf k).language := by
  rcases Text.toInt_cases s with ⟨hd, hk⟩ | ⟨_, hk⟩
  · obtain ⟨n, hn⟩ := Text.eq_zeros_append hd
    obtain rfl : s.number = k := by omega
    rw [numeralsOf, Regex.mkAppend_language]
    refine Language.mem_mul.2 ⟨_, ?_, _, Regex.mem_text.2 ⟨rfl, ?_⟩, hn.symm⟩
    · clear hn
      induction n with
      | zero => exact Language.nil_mem_kstar _
      | succ n ih =>
        exact Language.mem_kstar_iff_exists_nonempty.2 (by
          refine ⟨List.replicate (n + 1) [48], by simp [List.replicate_succ, List.flatten_replicate_singleton], ?_⟩
          intro y hy
          obtain rfl := List.eq_of_mem_replicate hy
          exact ⟨Regex.mem_range.2 ⟨48, rfl, le_refl _, le_refl _, by decide⟩, by simp⟩)
    · rw [hn] at hs
      simp only [Text.valid, List.all_append, Bool.and_eq_true] at hs ⊢
      exact hs.2
  · omega

theorem Form.regex_sound : ∀ {f : Form} {i : ℕ} {r : Regex} {c : Clause} {s : Text},
    f.regex t i = some (r, c) → v i = textValue s → Clause.True v c ∨ s ∈ r.language
  | .any, i, r, c, s, h, hs => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inr (Regex.mem_all.2 (ht.valid _ _ hs))
  | .literal, i, r, c, s, h, hs => by
    obtain ⟨u, hu, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact .inr (Regex.mem_text.2 ⟨text_inj hs (textAt_eq ht hu), ht.valid _ _ hs⟩)
  | .append f g, i, r, c, s, h, hs => by
    simp only [Form.regex] at h
    split at h
    · next a b hi =>
      obtain ⟨x, y, hx, hy, hi⟩ := of_append ht hi
      obtain rfl := text_inj hs hi
      split at h
      · next r1 c1 r2 c2 h1 h2 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [true_append]
        rcases Form.regex_sound h1 hx with h1 | h1
        · exact .inl (.inl h1)
        · rcases Form.regex_sound h2 hy with h2 | h2
          · exact .inl (.inr h2)
          · exact .inr (by rw [Regex.mkAppend_language]; exact Language.mem_mul.2 ⟨x, h1, y, h2, rfl⟩)
      · simp at h
    · simp at h
  | .fact n b, i, r, c, s, h, hs => by
    obtain ⟨e, he, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨x, hx, hiff⟩ := factOf_sound ht he hs
    simp only [true_cons, true_is, true_nil, or_false, hx, SmtValue.Boolean.injEq]
    cases x <;> cases b <;> simp at hiff ⊢
    · exact Regex.mem_comp.2 ⟨ht.valid _ _ hs, hiff⟩
    · exact hiff
  | .code n lo hi, i, r, c, s, h, hs => by
    simp only [Form.regex] at h
    split at h
    · next hn =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨u, hu, hn, hone⟩ := of_code ht hn
      obtain rfl := text_inj hs hu
      simp only [true_cons, true_atMost, true_atLeast, true_nil, or_false, linear_eq ht hn]
      by_cases h : (lo : ℤ) ≤ s.toCode ∧ s.toCode ≤ hi
      · right
        rcases Text.toCode_cases (ht.valid _ _ hs) with ⟨_, _, h2, _⟩ | ⟨_, h1⟩
        · rw [hone (by omega)]
          exact Regex.mem_range.2 ⟨_, rfl, by omega, by omega, by omega⟩
        · omega
      · exact .inl (by push_cast; omega)
    · simp at h
  | .number n k, i, r, c, s, h, hs => by
    simp only [Form.regex] at h
    split at h
    · next hn =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨u, hu, hn⟩ := of_toInt ht hn
      obtain rfl := text_inj hs hu
      simp only [true_cons, true_atMost, true_atLeast, true_nil, or_false, linear_eq ht hn]
      by_cases h : s.toInt = k
      · exact .inr (mem_numeralsOf (ht.valid _ _ hs) h)
      · exact .inl (by push_cast; omega)
    · simp at h
  | .equal e f, i, r, c, s, h, hs => by
    simp only [Form.regex] at h
    split at h
    · next a b he =>
      obtain ⟨x, he, hx⟩ := of_eq ht he
      split at h
      · next j hj =>
        obtain ⟨⟨r', c'⟩, hf, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp only [true_cons, true_is, he, SmtValue.Boolean.injEq]
        cases x with
        | false => exact .inl (.inl rfl)
        | true =>
          have hab := hx.1 rfl
          have hvj : v j = textValue s := by
            split at hj
            · next h => rw [← Option.some.inj hj, ← hab, h, hs]
            · split at hj
              · next h => rw [← Option.some.inj hj, hab, h, hs]
              · simp at hj
          rcases Form.regex_sound hf hvj with h | h
          · exact .inl (.inr h)
          · exact .inr h
      · simp at h
    · simp at h
  | .part r' p f, i, r, c, s, h, hs => by
    simp only [Form.regex] at h
    split at h
    · next a j n x y e c' hr hx hy hf =>
      split at h
      · next ha =>
        subst ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨u, j', m, hu, hj, hm, hr⟩ := of_substr ht hr
        obtain rfl := text_inj hs hu
        have hlen := Text.length_substr s j' m
        have hvalid := ht.valid _ _ hs
        rw [List.cons_append, true_cons, true_append, true_atMost, length_eq ht hx hr]
        by_cases h1 : (s.substr j' m).length = 0
        · exact .inl (.inl (by omega))
        rcases Form.regex_sound hf hr with h | h
        · exact .inl (.inr (.inr h))
        split at hlen
        · omega
        rw [Text.substr_of_nonneg (by omega)] at h hlen h1
        have hplace := p.elsewhere_sound (j := j'.toNat) (n := ((s.drop j'.toNat).take m.toNat).length)
          (v := v) hvalid (by omega) ((linear_eq ht hj).trans (Int.toNat_of_nonneg (by omega)).symm)
          (by rw [length_eq ht hx hr, Text.substr_of_nonneg (by omega)]) (length_eq ht hy hs)
        rcases hplace with h2 | ⟨h2, h3⟩
        · exact .inl (.inr (.inl h2))
        · right
          have hsplit : s = s.take j'.toNat ++ ((s.drop j'.toNat).take m.toNat ++
              (s.drop j'.toNat).drop ((s.drop j'.toNat).take m.toNat).length) := by
            rw [List.prefix_iff_eq_append.1 (List.take_prefix m.toNat (s.drop j'.toNat)), List.take_append_drop]
          rw [Regex.mkAppend_language, Regex.mkAppend_language, hsplit]
          exact Language.mem_mul.2 ⟨_, h2, _, Language.mem_mul.2 ⟨_, h, _, h3, rfl⟩, rfl⟩
      · simp at h
    · simp at h
  | .within lo hi, i, r, c, s, h, hs => by
    obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [true_outside (length_eq ht hx hs)]
    by_cases h : s.length < lo ∨ ∃ n, hi = some n ∧ n < s.length
    · exact .inl h
    · push Not at h
      exact .inr (mem_lengthIn (ht.valid _ _ hs) h.1 h.2)
  | .both f g, i, r, c, s, h, hs => by
    simp only [Form.regex] at h
    split at h
    · next r1 c1 r2 c2 h1 h2 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [true_append]
      rcases Form.regex_sound h1 hs with h1 | h1
      · exact .inl (.inl h1)
      · rcases Form.regex_sound h2 hs with h2 | h2
        · exact .inl (.inr h2)
        · exact .inr (by rw [Regex.mkInter_language]; exact ⟨h1, h2⟩)
    · simp at h

theorem lengthClauses_sound {i lo : ℕ} {f : Form} {hi : Option ℕ} :
    ∀ c ∈ lengthClauses t i f lo hi, Clause.True v c := by
  unfold lengthClauses
  split
  · next x r c hx hf =>
    split
    · next h =>
      rw [Bool.and_eq_true] at h
      obtain ⟨s, hs, hx⟩ := ht.length _ _ hx
      rw [all_cons, true_append, true_outside hx]
      refine ⟨?_, all_nil⟩
      rcases Form.regex_sound ht hf hs with h' | h'
      · exact .inr h'
      · by_contra! hno
        obtain ⟨⟨h1, h2⟩, _⟩ := hno
        exact Regex.noWord_spec h.2 (w := s) h1 (fun n hn => h2 n (Option.mem_def.1 hn))
          (by rw [Regex.simplify_language]; exact h')
    · exact all_nil
  · exact all_nil

/-! ## All of them -/

theorem TextAxiom.sound (a : TextAxiom) : ∀ c ∈ a.clauses t, Clause.True v c := by
  cases a with
  | meaning m => exact m.sound ht
  | chain c => exact c.sound ht
  | length i f lo hi => exact lengthClauses_sound ht

theorem TextAxiom.covers_sound (a : TextAxiom) (atoms : List ℕ) :
    ∀ c ∈ a.covers t atoms, Holds c v := by
  intro c hc
  obtain ⟨d, hd, hc⟩ := List.mem_filterMap.1 hc
  exact Clause.cover_sound ht hc (a.sound ht d hd)

end

end Eremos.Cover
