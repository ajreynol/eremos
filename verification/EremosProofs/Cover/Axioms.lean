import Eremos.Cover.Axioms
import EremosProofs.Bridge
import EremosProofs.Cover.Given
import EremosProofs.Cover.Position
import EremosProofs.Cover.TextAxioms
import EremosProofs.LinearReal
import EremosProofs.Polynomial
import EremosProofs.Quantifier
import EremosProofs.Rules

/-!
# New terms change nothing, and the axioms hold

* `true_extend`: a model of a problem is a model of the problem with more nodes.
* `Axiom.covers_sound`: every axiom holds in every model, or in those that agree with the one that
  is given.
-/

namespace Eremos.Cover

open Smtm

/-! ## New nodes -/

theorem foldl_push_prefix {α : Type u} {β : Type v} (f : Array α → β → α) (l : List β)
    (done : Array α) (d : α) {i : Nat} (hi : i < done.size) :
    (l.foldl (fun done n => done.push (f done n)) done).getD i d = done.getD i d := by
  induction l generalizing done with
  | nil => rfl
  | cons n l ih =>
    rw [List.foldl_cons, ih _ (by rw [Array.size_push]; omega)]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hi]

theorem den_extend (p : Problem) (nodes : Array Node) (M : SmtModel) {i : Nat}
    (hi : i < p.nodes.size) : (p.extend nodes).den M i = p.den M i := by
  rw [← p.size_fold Op.toSmt] at hi
  unfold Problem.den Problem.term Problem.terms Problem.fold Problem.extend
  rw [Array.foldl_append, ← Array.foldl_toList (xs := nodes)]
  refine congrArg _ ((foldl_push_prefix (fun done (n : Node) =>
    n.op.toSmt (n.args.map fun a => done.getD a default)) _ _ default hi).trans rfl)

theorem true_extend {p : Problem} (hp : p.wellFormed = true) (nodes : Array Node) {M : SmtModel}
    (h : p.True M) : (p.extend nodes).True M := by
  intro a ha
  obtain ⟨hi, _⟩ := Problem.sortOf_node (Problem.sortOf_assert hp ha)
  rw [den_extend p nodes M hi]
  exact h a ha

/-! ## Axioms -/

section

/-- The bits of a mask, as arithmetic. -/
theorem and_mask (x n l : Nat) :
    x &&& ((2 ^ n - 1) * 2 ^ l) = x / 2 ^ l % 2 ^ n * 2 ^ l := Nat.eq_of_testBit_eq fun k => by
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : l ≤ k
  · simp [h, Nat.sub_add_cancel h, Bool.and_comm]
  · simp [h]

/-- The number in a field, for one in the whole. -/
def Field.apply (f : Field) (x : Nat) : Nat :=
  (match f.width with
    | some n => x / 2 ^ f.low % 2 ^ n
    | none => x / 2 ^ f.low) * 2 ^ f.back

theorem maskOf_apply {w a c x : Nat} {f : Field} (hx : x < 2 ^ w) (h : maskOf w a c = some f) :
    f.arg = a ∧ f.apply x = x &&& c := by
  unfold maskOf at h
  dsimp only at h
  generalize Bits.lowestOne c = l at h
  generalize (c / 2 ^ l).log2 + 1 = n at h
  split at h
  · next hc =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    rw [hc, and_mask, Field.apply]
    split
    · next m hm =>
      split at hm
      · simp at hm
      · obtain rfl := Option.some.inj hm; rfl
    · next hm =>
      split at hm
      · next hw =>
        have : x / 2 ^ l < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l), ← Nat.pow_add, Nat.add_comm, ← hw]
          exact hx
        rw [Nat.mod_eq_of_lt this]
      · simp at hm
  · simp at h

variable {p : Problem} (hp : p.wellFormed = true) {M : SmtModel} (hM : model_wf M)
include hp hM

/-- What is known of a node that was found. -/
theorem spec_find {index : Index} {n : Node} {i : Nat} (h : find p index n = some i) :
    n.op.Spec (n.args.map (p.den M)) (p.den M i) := by
  obtain ⟨_, h⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 (by simpa using h)
  exact p.spec hp hM hi

/-- A bit-vector is the remainder of an integer that equals it modulo `2 ^ w`. -/
theorem wordToInt_eq_mod {a b x s w : Nat} (ha : p.nodes[a]? = some ⟨.wordToInt, [x]⟩)
    (hb : p.nodes[b]? = some ⟨.mod (2 ^ w : Nat), [s]⟩) (hx : p.sortOf x = some (.word w))
    (h : p.linears.getD s (.term s) = (p.sums p.linears).getD x (.term x)) :
    p.den M a = p.den M b := by
  have node : ∀ {i : Nat} {n : Node}, p.nodes[i]? = some n →
      n.op.Spec (n.args.map (p.den M)) (p.den M i) := by
    intro i n h
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 h
    exact p.spec hp hM hi
  have hall := fun i hi => p.spec hp hM (i := i) hi
  obtain ⟨n, hn, hxn⟩ := eq_wordValue_of_typeof (Problem.typeof_den hM hx)
  obtain ⟨w', n', _, hargs, ha⟩ := spec_wordToInt (node ha)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
  obtain ⟨_, rfl⟩ := wordValue_inj (hxn.symm.trans hargs)
  obtain ⟨t, _, hs, hb⟩ := spec_mod (node hb)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hs
  have hsum := sums_sound hall x w n hxn hn
  rw [← h, linears_sound hall, numOf_numeral hs] at hsum
  rw [ha, hb, SmtValue.Numeral.injEq, hsum.eq]
  exact (Int.emod_eq_of_lt (by omega) (by exact_mod_cast hn)).symm

/-- Bit-vectors are equal if they have the same bits. -/
theorem difference_sound {index : Index} {i j a b w : Nat}
    (hi : Op.Spec .eq [p.den M a, p.den M b] (p.den M i))
    (hj : find p index ⟨.wordBinary .xor w, [a, b]⟩ = some j) :
    ∀ c ∈ ([[(i, .bool true), (j, .num (.atLeast 1))],
      [(i, .bool false), (j, .num (.point 0))]] : List Cover), Holds c (p.den M) := by
  obtain ⟨u, v, e, huv, hi, hiff⟩ := spec_eq hi
  obtain ⟨x, y, _, _, hlt, hxy, hj⟩ := spec_xor (spec_find hp hM hj)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at huv hxy
  rw [← huv.1, ← huv.2, hxy.1, hxy.2] at hiff
  have hiff : e = true ↔ x ^^^ y = 0 :=
    hiff.trans ⟨fun h => by rw [(wordValue_inj h).2, Nat.xor_self],
      fun h => by
        rw [← Nat.xor_zero x, ← Nat.xor_self y, ← Nat.xor_assoc, h, Nat.zero_xor]⟩
  have hj' := (congrArg num? hj).trans (num?_wordValue hlt)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Holds,
    exists_eq_or_imp, exists_eq_left, hi, Dom.mem_bool]
  by_cases h : x ^^^ y = 0
  · exact ⟨.inl (hiff.2 h), .inr (Dom.mem_num_of hj' (by simp [h, Itv.mem_point]))⟩
  · refine ⟨.inr (Dom.mem_num_of hj' (Itv.mem_atLeast.2 (by omega))), .inl ?_⟩
    exact Bool.eq_false_iff.2 fun he => h (hiff.1 he)

/-- Bit-vectors that are the same sum modulo `2 ^ w` are equal. -/
theorem eq_of_sums {a b w : Nat} (ha : p.sortOf a = some (.word w))
    (hs : __smtx_typeof_value (p.den M a) = __smtx_typeof_value (p.den M b))
    (h : (((p.sums p.linears).getD a (.term a)).sub ((p.sums p.linears).getD b (.term b))).wrap w
      = {}) : p.den M a = p.den M b := by
  have hall := fun i hi => p.spec hp hM (i := i) hi
  have ht := Problem.typeof_den hM ha
  obtain ⟨x, hx, hax⟩ := eq_wordValue_of_typeof ht
  obtain ⟨y, hy, hby⟩ := eq_wordValue_of_typeof (hs.symm.trans ht)
  have key := Linear.eval_wrap (f := numOf (p.den M)) w
    (((p.sums p.linears).getD a (.term a)).sub ((p.sums p.linears).getD b (.term b)))
  rw [h, Linear.eval_sub, Linear.eval_const] at key
  have hab := ((sums_sound hall a w x hax hx).symm.trans
    (Int.modEq_iff_dvd.2 (by simpa using (Int.modEq_zero_iff_dvd.1 key.symm).neg_right))).trans
      (sums_sound hall b w y hby hy)
  rw [hax, hby, show x = y from by
    have := hab.eq
    rwa [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hy), Int.natCast_inj] at this]

/-- Two bit-vectors differ if their sums differ by a number other than `0`. -/
theorem ne_of_sums {a b w : Nat} (ha : p.sortOf a = some (.word w))
    (hterms : ((((p.sums p.linears).getD a (.term a)).sub
      ((p.sums p.linears).getD b (.term b))).wrap w).terms = [])
    (hconst : ((((p.sums p.linears).getD a (.term a)).sub
      ((p.sums p.linears).getD b (.term b))).wrap w).const % (2 ^ w : Nat) ≠ 0) :
    p.den M a ≠ p.den M b := by
  intro hab
  have hall := fun i hi => p.spec hp hM (i := i) hi
  have ht := Problem.typeof_den hM ha
  obtain ⟨x, hx, hax⟩ := eq_wordValue_of_typeof ht
  have key := Linear.eval_wrap (f := numOf (p.den M)) w
    (((p.sums p.linears).getD a (.term a)).sub ((p.sums p.linears).getD b (.term b)))
  rw [Linear.eval_sub, Linear.eval_of_terms _ hterms] at key
  have hsub := (sums_sound hall a w x hax hx).sub (sums_sound hall b w x (hab ▸ hax) hx)
  rw [sub_self] at hsub
  exact hconst (key.trans hsub)

/-- What the second of two numbers is more than the first. -/
theorem difference_eq {t : Tables} (ht : t.linears = p.linears) (a b : Nat) :
    (axiomsOf.difference t a b).eval (numOf (p.den M)) =
      numOf (p.den M) b - numOf (p.den M) a := by
  have hall := fun i hi => p.spec hp hM (i := i) hi
  rw [axiomsOf.difference, ht, Linear.eval_sub, linears_sound hall, linears_sound hall]

/-- The same for real numbers. -/
theorem realDifference_eq {t : Tables} (ht : t.quotients = p.quotients p.sorts p.linears)
    (a b : Nat) : ∃ k : ℝ, 0 < k ∧
      (axiomsOf.realDifference t a b).evalReal (realOf (p.den M)) =
        k * (realOf (p.den M) b - realOf (p.den M) a) := by
  have hq := quotients_sound (p.num_of_sorts hM) fun i hi => p.spec hp hM (i := i) hi
  obtain ⟨hpos, h⟩ := Quotient.is_add (hq b) (Quotient.is_scale (-1) (hq a))
  rw [← ht] at hpos h
  refine ⟨_, Nat.cast_pos.2 hpos, h.trans ?_⟩
  push_cast; ring

/-- Integers with the same polynomial are equal. -/
theorem eq_of_polynomial {a b : Nat} (ha : p.sortOf a = some .int) (hb : p.sortOf b = some .int)
    (h : p.polynomials.getD a (.term a) = p.polynomials.getD b (.term b)) :
    p.den M a = p.den M b := by
  have hall := fun i hi => p.spec hp hM (i := i) hi
  obtain ⟨x, hx⟩ := eq_numeral_of_typeof (Problem.typeof_den hM ha)
  obtain ⟨y, hy⟩ := eq_numeral_of_typeof (Problem.typeof_den hM hb)
  have hxy := polynomials_sound hall a
  rw [h, polynomials_sound hall b, numOf_numeral hx, numOf_numeral hy] at hxy
  rw [hx, hy, hxy]

/-- A value is what a constructor builds from its fields, or another one builds it. -/
theorem unfold_sound {i a b c : Nat} {d : Datatype} {args : List Nat}
    (hi : Op.Spec .eq [p.den M a, p.den M b] (p.den M i))
    (hb : p.nodes[b]? = some ⟨.construct d c, args⟩)
    (hargs : (args.zipIdx.all fun (x, k) => p.nodes[x]? == some ⟨.select d c k, [a]⟩) = true) :
    Holds [(i, .bool true), (a, .oneOf d.size (Bits.diff (Bits.mask d.size) (2 ^ c)))] (p.den M) := by
  obtain ⟨hb, ss, hf, hss⟩ := spec_construct (spec_node hp hM hb)
  have hsort : __smtx_typeof_value (p.den M a) = Srt.toSmt (.datatype d) := by
    rw [spec_eq_typeof hi, hb, d.typeof_built hf hss]
  obtain ⟨u, w, e, huw, hi, he⟩ := spec_eq hi
  simp only [List.cons.injEq, and_true] at huw
  obtain ⟨rfl, rfl⟩ := huw
  obtain ⟨c', us, ss', hf', hus, ha⟩ := d.exists_built hsort
  by_cases hc : c' = c
  · subst hc
    obtain rfl : ss' = ss := by simpa [hf'] using hf
    refine ⟨_, List.mem_cons_self, ?_⟩
    rw [hi, Dom.mem_bool, he, hb]
    rw [ha]
    have hlen : us.length = (args.map (p.den M)).length := hus.length_eq.trans hss.length_eq.symm
    refine congrArg _ (List.ext_getElem hlen fun k hk hk' => ?_)
    have hk' : k < args.length := by simpa using hk'
    have hx := List.all_eq_true.1 hargs (args[k], k) (List.mk_mem_zipIdx_iff_getElem?.2 (by simp))
    obtain ⟨u, v, hu, hv, h⟩ := spec_select (spec_node hp hM (by simpa using hx))
    obtain rfl := (List.cons.inj hu).1
    have := h us ha
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at this
    rw [this, List.getElem_map, hv]
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    rw [ha]
    refine Dom.mem_oneOf.2 ⟨c', d.built?_built _ _, ?_⟩
    simp [d.lt_size hf', Ne.symm hc]

omit hp hM in
theorem literalAt_eq {i : Nat} {k : Int} (h : literalAt p i = some k) :
    k ≠ 0 ∧ p.nodes[i]? = some ⟨.int k, []⟩ := by
  unfold literalAt at h
  split at h
  · split at h <;> simp_all
  · simp at h

theorem equation_sound {index : Index} {i : Nat} {other : Option Nat}
    (h : ∀ j, other = some j → p.den M i = p.den M j) :
    ∀ c ∈ axiomsOf.equation p index i other, Holds c (p.den M) := by
  unfold axiomsOf.equation
  split
  · next e he =>
    obtain ⟨j, hj, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨u, w, b, huw, he, hiff⟩ := spec_eq (spec_find hp hM he)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at huw
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left, he,
      Dom.mem_bool]
    rw [hiff, ← huw.1, ← huw.2]
    exact h j hj
  · simp

/-- `a = b * q + r`, unless `b` is `0`. -/
theorem division_sound {index : Index} {a b q t r e : Nat} {x y z : Int}
    (ha : p.den M a = .Numeral x) (hb : p.den M b = .Numeral y) (hq : p.den M q = .Numeral z)
    (hz : y ≠ 0 → z = x / y) {m : Nat} (hm : find p index ⟨.mul, [b, q]⟩ = some m)
    (hr : find p index ⟨.remainder, [a, b]⟩ = some r)
    (ht : find p index ⟨.add, [m, r]⟩ = some t) (he : find p index ⟨.eq, [a, t]⟩ = some e)
    (hy : y ≠ 0) : p.den M e = .Boolean true := by
  obtain ⟨y', z', hyz, hm⟩ := spec_mul (spec_find hp hM hm)
  obtain ⟨x', y'', w, hxy, hr, hw⟩ := spec_remainder (spec_find hp hM hr)
  obtain ⟨m', w', hmw, ht⟩ := spec_add (spec_find hp hM ht)
  obtain ⟨u, v, c, huv, he, hiff⟩ := spec_eq (spec_find hp hM he)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, ha, hb, hq, hm, hr,
    SmtValue.Numeral.injEq] at hyz hxy hmw huv
  obtain ⟨rfl, rfl⟩ := hyz
  obtain ⟨rfl, rfl⟩ := hxy
  obtain ⟨rfl, rfl⟩ := hmw
  obtain ⟨rfl, rfl⟩ := huv
  rw [he, SmtValue.Boolean.injEq, hiff, ht, hz hy, hw hy, SmtValue.Numeral.injEq]
  exact (Int.mul_ediv_add_emod _ _).symm

/-- What the line of an equation is. -/
theorem lineAt_spec {w i : Nat} {x : Linear} (h : lineAt p p.tables w i = some x) :
    ∃ b, p.den M i = .Boolean b ∧
      (b = true ↔ x.eval (numOf (p.den M)) ≡ 0 [ZMOD (2 ^ w : Nat)]) := by
  unfold lineAt Problem.tables at h
  split at h
  · next a b hi =>
    split at h
    · next ha =>
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨u, v, c, hargs, hc, hiff⟩ := spec_eq (spec_node hp hM hi)
      have hs := spec_eq_typeof (spec_node hp hM hi)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      have ht := Problem.typeof_den hM ha
      obtain ⟨x, hx, hax⟩ := eq_wordValue_of_typeof ht
      obtain ⟨y, hy, hby⟩ := eq_wordValue_of_typeof (hs.symm.trans ht)
      refine ⟨c, hc, ?_⟩
      rw [hiff, ← hargs.1, ← hargs.2, hax, hby, Linear.eval_sub]
      have key := (sum_spec hp hM hx hax).sub (sum_spec hp hM hy hby)
      constructor
      · intro h
        obtain ⟨_, rfl⟩ := wordValue_inj h
        simpa using key
      · intro h
        have h := key.symm.trans h
        rw [eq_of_modEq hx hy (by simpa using h.add_right (y : Int))]
    · simp at h
  · simp at h

theorem combined_spec {w : Nat} {others : List (Nat × Int)} {x : Linear}
    (h : combined p p.tables w others = some x) :
    x.eval (numOf (p.den M)) ≡ 0 [ZMOD (2 ^ w : Nat)] ∨
      Holds (others.map fun (i, _) => (i, Dom.bool false)) (p.den M) := by
  induction others generalizing x with
  | nil =>
    simp only [combined, Option.some.injEq] at h
    subst h
    exact .inl (by simp [Linear.eval_of_terms])
  | cons l rest ih =>
    obtain ⟨i, k⟩ := l
    simp only [combined, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, z, hz, rfl⟩ := h
    obtain ⟨b, hb, hiff⟩ := lineAt_spec hp hM hy
    rw [List.map_cons, holds_cons]
    cases b
    · exact .inr (.inl (by rw [hb]; exact Dom.mem_bool.2 rfl))
    · rcases ih hz with h | h
      · left
        rw [Linear.eval_add, Linear.eval_scale]
        simpa using ((hiff.1 rfl).mul_left k).add h
      · exact .inr (.inr h)

theorem combineCovers_sound {w e : Nat} {others : List (Nat × Int)} :
    ∀ c ∈ combineCovers p p.tables w e others, Holds c (p.den M) := by
  unfold combineCovers
  split
  · next x y hx hy =>
    obtain ⟨b, hb, hiff⟩ := lineAt_spec hp hM hx
    have key := Linear.eval_wrap (f := numOf (p.den M)) w (x.sub y)
    rw [Linear.eval_sub] at key
    dsimp only
    split
    · next h =>
      rw [h, Linear.eval_const] at key
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, holds_cons, hb,
        Dom.mem_bool]
      rcases combined_spec hp hM hy with h | h
      · exact .inl (hiff.2 (by simpa using key.symm.add h))
      · exact .inr h
    · split
      · next h =>
        rw [Linear.eval_of_terms _ h.1] at key
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, holds_cons, hb,
          Dom.mem_bool]
        rcases combined_spec hp hM hy with h' | h'
        · refine .inl (Bool.eq_false_iff.2 fun hb => h.2 ?_)
          have := key.trans ((hiff.1 hb).sub h')
          simpa [Int.ModEq] using this
        · exact .inr h'
      · simp
  · simp

omit hp hM in
/-- An equation holds if its sides are equal. -/
theorem equation_true {e a b : Nat} (he : Op.Spec .eq ([a, b].map (p.den M)) (p.den M e))
    (h : p.den M a = p.den M b) :
    ∀ c ∈ ([[(e, .bool true)]] : List Cover), Holds c (p.den M) := by
  obtain ⟨u, v, c, huv, he, hiff⟩ := spec_eq he
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at huv
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left, he,
    Dom.mem_bool]
  rw [hiff, ← huv.1, ← huv.2, h]

theorem disjointCovers_sound {index : Index} {w i : Nat} {overlap value : Option Nat}
    (h : ∀ o v, overlap = some o → value = some v → p.den M o = wordValue w 0 →
      p.den M i = p.den M v) :
    ∀ c ∈ disjointCovers p index w i overlap value, Holds c (p.den M) := by
  unfold disjointCovers
  dsimp only
  split
  · next test e he =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨o, ho, z, hz, t, ht, v, hv, e', he, rfl, rfl⟩ := he
    obtain ⟨x, y, b, hxy, hb, hiff⟩ := spec_eq (spec_find hp hM ht)
    obtain ⟨x', y', c, hxy', hc, hiff'⟩ := spec_eq (spec_find hp hM he)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy hxy'
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, holds_cons, holds_nil, hb, hc,
      Dom.mem_bool]
    cases b
    · exact .inl rfl
    · right
      rw [hiff', ← hxy'.1, ← hxy'.2]
      refine h o v ho hv ?_
      rw [hxy.1, hiff.1 rfl, ← hxy.2, (spec_word (spec_find hp hM hz)).1]
  · simp

theorem constantAt_eq {w i c x : Nat} (hx : x < 2 ^ w) (hi : p.den M i = wordValue w x)
    (h : constantAt (p.sums p.linears) w i = some c) : c = x := by
  unfold constantAt at h
  split at h
  · next k hk =>
    have hsum := sums_sound (fun i hi => p.spec hp hM (i := i) hi) i w x hi hx
    rw [hk] at hsum
    have hsum := hsum.eq
    simp only [Linear.eval, Linear.evalTerms, Int.add_zero] at hsum
    rw [Int.emod_eq_of_lt (a := (x : Int)) (by omega) (by exact_mod_cast hx)] at hsum
    obtain rfl := Option.some.inj h
    rw [hsum, Int.toNat_natCast]
  · simp at h

/-- A node that is a field has the value that the field gives. -/
theorem fieldOf_sound {i : Nat} {n : Node} {f : Field}
    (hspec : n.op.Spec (n.args.map (p.den M)) (p.den M i))
    (h : fieldOf (p.sums p.linears) n = some f) :
    ∃ w w' x, x < 2 ^ w ∧ f.apply x < 2 ^ w' ∧ p.den M f.arg = wordValue w x ∧
      p.den M i = wordValue w' (f.apply x) := by
  unfold fieldOf at h
  split at h
  · next w a b =>
    obtain ⟨x, y, hx, hy, hxy, hi⟩ := spec_wordBinary hspec
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy
    rw [WordBinary.apply] at hi
    split at h
    · next c hc =>
      obtain rfl := constantAt_eq hp hM hy hxy.2 hc
      obtain ⟨rfl, hf⟩ := maskOf_apply hx h
      have hlt : x &&& c < 2 ^ w := Nat.lt_of_le_of_lt Nat.and_le_left hx
      rw [Nat.mod_eq_of_lt hlt] at hi
      exact ⟨w, w, x, hx, hf ▸ hlt, hxy.1, hf ▸ hi⟩
    · obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
      obtain rfl := constantAt_eq hp hM hx hxy.1 hc
      obtain ⟨rfl, hf⟩ := maskOf_apply hy h
      have hlt : c &&& y < 2 ^ w := Nat.lt_of_le_of_lt Nat.and_le_left hx
      rw [Nat.mod_eq_of_lt hlt] at hi
      rw [Nat.and_comm] at hf
      exact ⟨w, w, y, hy, hf ▸ hlt, hxy.2, hf ▸ hi⟩
  · next w a b =>
    obtain ⟨x, y, hx, hy, hxy, hi⟩ := spec_wordBinary hspec
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy
    split at h
    · next k hk =>
      obtain rfl := constantAt_eq hp hM hy hxy.2 hk
      split at h
      · next hlt =>
        obtain rfl := Option.some.inj h
        have hle : x / 2 ^ k < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx
        rw [WordBinary.apply, ite_eq_left hlt, Nat.mod_eq_of_lt hle] at hi
        have hf : Field.apply { arg := a, low := k, width := none, back := 0 } x = x / 2 ^ k := by
          simp [Field.apply]
        exact ⟨w, w, x, hx, hf ▸ hle, hxy.1, hf ▸ hi⟩
      · simp at h
    · simp at h
  · next h' l a =>
    obtain rfl := Option.some.inj h
    generalize hus : [a].map (p.den M) = us at hspec
    generalize p.den M i = r at hspec
    cases hspec with
    | @extract w _ _ x _ _ hx =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
      have hf : Field.apply { arg := a, low := l, width := some (h' + 1 - l), back := 0 } x =
          x / 2 ^ l % 2 ^ (h' + 1 - l) := by simp [Field.apply]
      exact ⟨w, h' + 1 - l, x, hx, hf ▸ Nat.mod_lt _ (Nat.two_pow_pos _), hus, by rw [hf]⟩
  · simp at h

theorem fieldCovers_sound {index : Index} {i : Nat} {n : Node}
    (hspec : n.op.Spec (n.args.map (p.den M)) (p.den M i)) :
    ∀ c ∈ fieldCovers p p.tables index i n, Holds c (p.den M) := by
  unfold fieldCovers Problem.tables
  dsimp only
  split
  · next e he =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨f, hf, a, ha, q, hq, r, hr, k, hk, t, ht, z, hz, he⟩ := he
    obtain ⟨w, w', x, hx, hlt, harg, hi⟩ := fieldOf_sound hp hM hspec hf
    obtain ⟨_, _, _, hargs, ha⟩ := spec_wordToInt (spec_find hp hM ha)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    obtain ⟨_, rfl⟩ := wordValue_inj (harg.symm.trans hargs)
    obtain ⟨_, _, hargs, hq⟩ := spec_div (spec_find hp hM hq)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    obtain rfl := SmtValue.Numeral.inj (ha.symm.trans hargs)
    have hr : p.den M r = .Numeral ((match f.width with
        | some n => x / 2 ^ f.low % 2 ^ n
        | none => x / 2 ^ f.low : Nat) : Int) := by
      split at hr
      · next n hn =>
        obtain ⟨_, _, hargs, hr⟩ := spec_mod (spec_find hp hM hr)
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
        obtain rfl := SmtValue.Numeral.inj (hq.symm.trans hargs)
        rw [hr, hn]
        push_cast
        rfl
      · next hn =>
        obtain rfl := Option.some.inj hr
        rw [hq, hn]
        push_cast
        rfl
    have hk := spec_int (spec_find hp hM hk)
    obtain ⟨_, _, hargs, ht⟩ := spec_mul (spec_find hp hM ht)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    obtain rfl := SmtValue.Numeral.inj (hk.symm.trans hargs.1)
    obtain rfl := SmtValue.Numeral.inj (hr.symm.trans hargs.2)
    obtain ⟨_, _, _, hargs, hz⟩ := spec_wordToInt (spec_find hp hM hz)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    obtain ⟨_, rfl⟩ := wordValue_inj (hi.symm.trans hargs)
    refine equation_true (spec_find hp hM he) ?_
    rw [hz, ht, Field.apply]
    push_cast
    rw [Int.mul_comm]
  · simp

/-! ### Arrays and sets -/

omit hp hM in
theorem spec_write {us : List SmtValue} {w : SmtValue} (h : Op.Spec .write us w) :
    ∃ m n i e, us = [.Map m, i, e] ∧ w = .Map n ∧
      ∀ j, __smtx_map_lookup n j = if j = i then e else __smtx_map_lookup m j := by
  cases h with | write _ h => exact ⟨_, _, _, _, rfl, rfl, h⟩

omit hp hM in
theorem spec_difference {us : List SmtValue} {i : SmtValue} (h : Op.Spec .difference us i) :
    ∃ m n, (us = [.Map m, .Map n] ∨ us = [.Set m, .Set n]) ∧
      (m ≠ n → __smtx_map_lookup m i ≠ __smtx_map_lookup n i) := by
  cases h with
  | difference _ _ h => exact ⟨_, _, .inl rfl, h⟩
  | setDifference _ _ h => exact ⟨_, _, .inr rfl, h⟩

theorem isWritten_sound {r e : Nat} (h : isWritten p r e = true) : p.den M r = p.den M e := by
  unfold isWritten at h
  split at h
  · next w i hr =>
    split at h
    · next a j x hw =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨m, k, hm, hr⟩ := spec_read (spec_node hp hM hr)
      obtain ⟨m', n, k', y, hargs, hw, hn⟩ := spec_write (spec_node hp hM hw)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm hargs
      rw [hw, SmtValue.Map.injEq] at hm
      rw [hr, ← hm.1, hn, ← hm.2, hargs.2.1, ite_eq_left rfl, hargs.2.2]
    · simp at h
  · simp at h

theorem isKept_sound {c r s : Nat} (h : isKept p c r s = true) :
    p.den M c = .Boolean true ∨ p.den M r = p.den M s := by
  unfold isKept at h
  split at h
  · next x y w j a k hc hr hs =>
    split at h
    · next b i e hw =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hxy⟩ := h
      obtain ⟨m, u, hm, hr⟩ := spec_read (spec_node hp hM hr)
      obtain ⟨m', u', hm', hs⟩ := spec_read (spec_node hp hM hs)
      obtain ⟨m'', n, v, z, hargs, hw, hn⟩ := spec_write (spec_node hp hM hw)
      obtain ⟨x', y', t, hx, hc, ht⟩ := spec_eq (spec_node hp hM hc)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm hm' hargs hx
      rw [hw, SmtValue.Map.injEq] at hm
      rw [hm'.1, SmtValue.Map.injEq] at hargs
      by_cases h : u = v
      · left
        rw [hc, ht.2]
        rw [← hx.1, ← hx.2]
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hargs.2.1, hm.2, h]
      · right
        rw [hr, ← hm.1, hn, ite_eq_right h, hs, hargs.1, ← hm.2, hm'.2]
    · simp at h
  · simp at h

theorem isDifference_sound {a b r s : Nat} (h : isDifference p a b r s = true)
    (hne : p.den M a ≠ p.den M b) : p.den M r ≠ p.den M s := by
  unfold isDifference at h
  split at h
  · next x d y e hr hs =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hd⟩ := h
    obtain ⟨m, i, hm, hr⟩ := spec_read (spec_node hp hM hr)
    obtain ⟨n, j, hn, hs⟩ := spec_read (spec_node hp hM hs)
    obtain ⟨m', n', hargs, h⟩ := spec_difference (spec_node hp hM hd)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm hn hargs
    rw [hm.1, hn.1] at hargs hne
    simp only [SmtValue.Map.injEq, reduceCtorEq, false_and, or_false, ne_eq] at hargs hne
    rw [hr, hs, ← hm.2, ← hn.2, hargs.1, hargs.2]
    exact h (hargs.1 ▸ hargs.2 ▸ hne)
  · next x d y e hr hs =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hd⟩ := h
    obtain ⟨m, i, _, hm, hr, hr'⟩ := spec_member (spec_node hp hM hr)
    obtain ⟨n, j, _, hn, hs, hs'⟩ := spec_member (spec_node hp hM hs)
    obtain ⟨m', n', hargs, h⟩ := spec_difference (spec_node hp hM hd)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm hn hargs
    rw [hm.1, hn.1] at hargs hne
    simp only [SmtValue.Set.injEq, reduceCtorEq, false_and, false_or, ne_eq] at hargs hne
    rw [hr, hs, ← hr', ← hs', ← hm.2, ← hn.2, hargs.1, hargs.2]
    exact h (hargs.1 ▸ hargs.2 ▸ hne)
  · simp at h

omit hp hM in
theorem sameTruth_sound {i j : Nat} {v : Nat → SmtValue} {a b : Bool} (hi : v i = .Boolean a)
    (hj : v j = .Boolean b) (h : a = true ↔ b = true) : ∀ c ∈ sameTruth i j, Holds c v := by
  obtain rfl := Bool.eq_iff_iff.2 h
  simp only [sameTruth, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Holds,
    exists_eq_or_imp, exists_eq_left, hi, hj, Dom.mem_bool]
  cases a <;> simp

omit hp hM in
theorem _root_.Eremos.SetOp.covers_sound {f : SetOp} {m x y : Nat} {v : Nat → SmtValue} {a b : Bool}
    (hm : v m = .Boolean (f.apply a b)) (hx : v x = .Boolean a) (hy : v y = .Boolean b) :
    ∀ c ∈ f.covers m x y, Holds c v := by
  cases f <;> simp only [SetOp.covers, SetOp.apply, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Holds, exists_eq_or_imp, exists_eq_left, hm, hx, hy, Dom.mem_bool] <;>
    cases a <;> cases b <;> simp

theorem memberCovers_sound (m : Nat) (parts : List Nat) :
    ∀ c ∈ memberCovers p m parts, Holds c (p.den M) := by
  unfold memberCovers
  split
  · next u j hm =>
    obtain ⟨s, k, b, hargs, hb, hlookup⟩ := spec_member (spec_node hp hM hm)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    have hhas : b = true ↔ Has s k := by simp [Has, hlookup]
    split
    · next hu =>
      obtain ⟨m', hm', hno⟩ := spec_emptySet (spec_node hp hM hu)
      rw [hargs.1, SmtValue.Set.injEq] at hm'
      subst hm'
      have : b = false := by simpa [hlookup] using hno k
      simp [Holds, hb, this, Dom.mem_bool]
    · next y hu =>
      split
      · next hy =>
        subst hy
        have hu := spec_node hp hM hu
        rw [hargs.1] at hu
        cases hu with
        | singleton _ hiff =>
          have : b = true := by rw [hhas, hiff, hargs.2]
          simp [Holds, hb, this, Dom.mem_bool]
      · simp
    · next y e hu =>
      split
      · next he =>
        have hu := spec_node hp hM hu
        rw [hargs.1] at hu
        cases hu with
        | singleton _ hiff =>
          rcases he with he | he <;>
            obtain ⟨w, z, t, hwz, het, ht⟩ := spec_eq (spec_node hp hM he) <;>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hwz <;>
            refine sameTruth_sound hb het ?_ <;>
            rw [hhas, hiff, ht, ← hwz.1, ← hwz.2, hargs.2]
          exact eq_comm
      · simp
    · next f a c x y hu =>
      split
      · next hxy =>
        have hu := spec_node hp hM hu
        obtain ⟨s1, k1, b1, hargs1, hb1, hlookup1⟩ := spec_member (spec_node hp hM hxy.1)
        obtain ⟨s2, k2, b2, hargs2, hb2, hlookup2⟩ := spec_member (spec_node hp hM hxy.2)
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs1 hargs2 hu
        rw [hargs.1, hargs1.1, hargs2.1] at hu
        cases hu with
        | setOp _ hiff =>
          have := hiff k b1 b2 (by simp [Has, ← hargs.2, hargs1.2, hlookup1])
            (by simp [Has, ← hargs.2, hargs2.2, hlookup2])
          refine SetOp.covers_sound ?_ hb1 hb2
          rw [hb, Bool.eq_iff_iff.2 (hhas.trans this)]
      · simp
    · simp
  · simp

theorem single_sound {i e a u : Nat} {s : Srt} (hi : p.nodes[i]? = some ⟨.isSingleton s, [a]⟩)
    (he : p.nodes[e]? = some ⟨.eq, [a, u]⟩) (hu : isPicked p a u = true) :
    ∀ c ∈ sameTruth i e, Holds c (p.den M) := by
  unfold isPicked at hu
  split at hu
  · next d hu' =>
    split at hu
    · next b z hd =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hu
      obtain ⟨rfl, hz⟩ := hu
      split at hz
      · next hz' =>
        obtain ⟨m, n, hargs, hdiff⟩ := spec_difference (spec_node hp hM hd)
        obtain ⟨x, y, t, hxy, het, ht⟩ := spec_eq (spec_node hp hM he)
        have htypes := spec_eq_typeof (spec_node hp hM he)
        -- Both sets have values of their sorts, so they are equal if they have the same elements.
        have hb : Ranges M (.Set s.toSmt) (p.den M b) := by
          obtain ⟨hlt, hnode⟩ := Array.getElem?_eq_some_iff.1 hi
          obtain ⟨t, ht⟩ := Problem.exists_sortOf hp hlt
          obtain ⟨_, ss, hs, hss⟩ := Problem.sortOf_node ht
          rw [hnode] at hs hss
          obtain _ | ⟨hb, _ | _⟩ := hss
          rename_i r
          have : r = .set s := by
            unfold Op.sort at hs
            split at hs <;> simp_all
          subst this
          exact p.den_ranges hM hb.2
        have hu : Ranges M (.Set s.toSmt) (p.den M u) := by
          obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.1 hu'
          obtain ⟨t, ht⟩ := Problem.exists_sortOf hp hlt
          have := p.den_ranges hM ht
          exact ⟨htypes ▸ hb.1, this.2⟩
        have hi := spec_node hp hM hi
        have hspec := spec_node hp hM hu'
        have hz := spec_node hp hM hz'
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs hxy hi hspec
        obtain ⟨m', hm', _⟩ := eq_set_of_typeof hb.1
        obtain ⟨k, hk, _⟩ := eq_set_of_typeof hu.1
        rw [hm'] at hi hb hargs
        rw [hk] at hspec hu
        generalize hc : p.den M i = vi at hi
        obtain ⟨n', hn', hno⟩ := spec_emptySet hz
        rw [hn'] at hargs
        cases hi with
        | isSingleton hiff =>
          cases hspec with
          | singleton _ hone =>
            simp only [reduceCtorEq, false_and, false_or, SmtValue.Set.injEq] at hargs
            obtain ⟨rfl, rfl⟩ := hargs
            refine sameTruth_sound hc het ?_
            rw [hiff, ht, ← hxy.1, ← hxy.2, hm', hk, SmtValue.Set.injEq]
            refine ⟨fun ⟨w, hw⟩ => ?_, fun h => ⟨_, h ▸ hone⟩⟩
            have hin := hdiff (by rintro rfl; simpa [Has, hno] using (hw w).2 rfl)
            obtain ⟨b, hb', hiff⟩ := (isSet_iff.2 hb).lookup (p.den M d)
            rw [hb', hno] at hin
            have : Has m' (p.den M d) := hiff.1 (by simpa using hin)
            exact (isSet_iff.2 hb).ext (isSet_iff.2 hu) fun y => by rw [hw, hone, (hw _).1 this]
      · simp at hz
    · simp at hu
  · simp at hu

theorem Element.covers_sound (e : Element) : ∀ c ∈ e.covers p, Holds c (p.den M) := by
  unfold Element.covers
  split
  · split
    · next r e hq =>
      split
      · next h => simpa using equation_true (spec_node hp hM hq) (isWritten_sound hp hM h)
      · simp
    · simp
  · split
    · next q c ho =>
      split
      · next r s hq =>
        split
        · next h =>
          obtain ⟨x, y, hxy, ho⟩ := spec_or (spec_node hp hM ho)
          obtain ⟨u, v, t, huv, hq, ht⟩ := spec_eq (spec_node hp hM hq)
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy huv
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left, ho,
            Dom.mem_bool]
          rcases isKept_sound hp hM h with h | h
          · rw [hxy.2, SmtValue.Boolean.injEq] at h; simp [h]
          · rw [hq, SmtValue.Boolean.injEq] at hxy
            rw [huv.1, huv.2] at h
            simp [← hxy.1, ht.2 h]
        · simp
      · simp
    · simp
  · split
    · next a b r s he hq =>
      split
      · next h =>
        obtain ⟨u, v, t, huv, he, ht⟩ := spec_eq (spec_node hp hM he)
        obtain ⟨u', v', t', huv', hq, ht'⟩ := spec_eq (spec_node hp hM hq)
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at huv huv'
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_or_imp,
          exists_eq_left, he, hq, Dom.mem_bool]
        have h := isDifference_sound hp hM h
        rw [huv.1, huv.2, huv'.1, huv'.2] at h
        cases t <;> cases t' <;> simp_all
      · simp
    · simp
  · exact memberCovers_sound hp hM _ _
  · split
    · next hi he =>
      split
      · next h => obtain ⟨rfl, h⟩ := h; exact single_sound hp hM hi he h
      · simp
    · simp

omit hp hM in
theorem exists_pairsOf {α : Type} {R : α → α → Prop} : ∀ {l : List α}, ¬ l.Pairwise R →
    ∃ q ∈ pairsOf l, ¬ R q.1 q.2
  | [], h => absurd .nil h
  | a :: l, h => by
    rw [List.pairwise_cons, not_and_or] at h
    rcases h with h | h
    · push Not at h
      obtain ⟨b, hb, hab⟩ := h
      exact ⟨(a, b), List.mem_append_left _ (List.mem_map_of_mem hb), hab⟩
    · obtain ⟨q, hq, hqr⟩ := exists_pairsOf h
      exact ⟨q, List.mem_append_right _ hq, hqr⟩

omit hp hM in
theorem exists_of_mapM {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM f = some l' → ∀ a ∈ l, ∃ b ∈ l', f a = some b
  | [], _, _, _, ha => absurd ha List.not_mem_nil
  | a :: l, l', h, a', ha' => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨c, hc, hfc⟩ := exists_of_mapM hbs a' ha'
      exact ⟨c, List.mem_cons_of_mem _ hc, hfc⟩

/-- One of the equations between the arguments of a `distinct` that is false is true. -/
theorem distinct_sound {index : Index} {i : Nat} {args equations : List Nat}
    (hspec : Op.Spec .distinct (args.map (p.den M)) (p.den M i))
    (h : (pairsOf args).mapM (fun (a, b) =>
      find p index ⟨.eq, [a, b]⟩ <|> find p index ⟨.eq, [b, a]⟩) = some equations) :
    Holds ((i, .bool true) :: equations.map ((·, .bool true))) (p.den M) := by
  generalize hv : p.den M i = v at hspec
  cases hspec with | @distinct _ v hiff =>
  cases v with
  | true => exact ⟨_, List.mem_cons_self, hv ▸ Dom.mem_bool.2 rfl⟩
  | false =>
    rw [List.pairwise_map] at hiff
    obtain ⟨⟨a, b⟩, hab, heq⟩ := exists_pairsOf (mt hiff.2 Bool.false_ne_true)
    rw [not_not] at heq
    obtain ⟨e, he, hfind⟩ := exists_of_mapM h _ hab
    dsimp only at hfind heq
    refine ⟨(e, .bool true), List.mem_cons_of_mem _ (List.mem_map_of_mem he), ?_⟩
    have hor : find p index ⟨.eq, [a, b]⟩ = some e ∨ find p index ⟨.eq, [b, a]⟩ = some e := by
      cases hf : find p index ⟨.eq, [a, b]⟩ with
      | none => rw [hf] at hfind; exact .inr hfind
      | some e' => rw [hf] at hfind; exact .inl hfind
    rcases hor with hfind | hfind <;>
    · obtain ⟨u, w, c, huw, he, hc⟩ := spec_eq (spec_find hp hM hfind)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at huw
      rw [he, Dom.mem_bool, hc, ← huw.1, ← huw.2]
      first | exact heq | exact heq.symm

theorem axiomsOf_sound {index : Index} {i : Nat} (hi : i < p.nodes.size) :
    ∀ c ∈ axiomsOf p p.tables index i p.nodes[i],
      Holds c (p.den M) := by
  have hspec := p.spec hp hM hi
  generalize p.nodes[i] = n at hspec
  have hbool : ∀ {i : Nat} {b c : Bool}, p.den M i = .Boolean b →
      (p.den M i ∈ Dom.bool c ↔ b = c) := fun h => h ▸ Dom.mem_bool
  unfold axiomsOf Problem.tables
  dsimp only
  split
  · next a b =>
    simp only [List.forall_mem_append]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    all_goals split
    · next j k hj hk =>
      obtain ⟨u, w, e, hargs, he, hiff⟩ := spec_eq hspec
      obtain ⟨x, y, hxy, hj⟩ := spec_le (spec_find hp hM hj)
      obtain ⟨y', x', hyx, hk⟩ := spec_le (spec_find hp hM hk)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs hxy hyx
      rw [hxy.1, hxy.2] at hargs
      rw [hxy.1, hxy.2] at hyx
      simp only [SmtValue.Numeral.injEq] at hyx
      obtain ⟨rfl, rfl⟩ := hyx
      obtain ⟨rfl, rfl⟩ := hargs
      simp only [SmtValue.Numeral.injEq] at hiff
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Holds,
        exists_eq_or_imp, exists_eq_left, hbool he, hbool hj, hbool hk, decide_eq_true_eq,
        decide_eq_false_iff_not]
      rcases lt_trichotomy x y with h | h | h <;> cases e <;>
        simp_all [le_of_lt, not_le_of_gt]
    · simp
    · next j k hj hk =>
      obtain ⟨u, w, e, hargs, he, hiff⟩ := spec_eq hspec
      obtain ⟨x, y, c, hxy, hj, hc⟩ := spec_realLe (spec_find hp hM hj)
      obtain ⟨y', x', d, hyx, hk, hd⟩ := spec_realLe (spec_find hp hM hk)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs hxy hyx
      rw [hxy.1, hxy.2] at hargs
      rw [hxy.1, hxy.2] at hyx
      simp only [SmtValue.Real.injEq] at hyx
      obtain ⟨rfl, rfl⟩ := hyx
      obtain ⟨rfl, rfl⟩ := hargs
      simp only [SmtValue.Real.injEq] at hiff
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Holds,
        exists_eq_or_imp, exists_eq_left, hbool he, hbool hj, hbool hk]
      rcases lt_trichotomy x y with h | h | h <;> cases e <;> cases c <;> cases d <;>
        simp_all [le_of_lt, not_le_of_gt]
    · simp
    · next h =>
      obtain ⟨u, w, e, hargs, he, hiff⟩ := spec_eq hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      have hsort : p.sortOf a = some .real := by simpa [Problem.sortOf] using h.1
      obtain ⟨x, hx⟩ := eq_real_of_typeof (p.typeof_den hM hsort)
      obtain ⟨y, hy⟩ := eq_real_of_typeof
        ((spec_eq_typeof hspec).symm.trans (p.typeof_den hM hsort))
      obtain ⟨k, hk, hdiff⟩ := realDifference_eq hp hM (t := p.tables) rfl a b
      rw [Problem.tables] at hdiff
      rw [Linear.evalReal_of_isEmpty _ (List.isEmpty_iff.2 h.2), realOf_real hx,
        realOf_real hy] at hdiff
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left,
        hbool he]
      rw [Bool.eq_iff_iff, hiff, ← hargs.1, ← hargs.2, hx, hy, SmtValue.Real.injEq,
        decide_eq_true_eq]
      have hk := hk.ne'
      constructor
      · intro hxy
        rw [hxy, sub_self, mul_zero] at hdiff
        exact_mod_cast hdiff
      · intro h0
        have : (0 : ℝ) = k * (y - x) := by rw [← hdiff]; exact_mod_cast h0.symm
        have := (mul_eq_zero.1 this.symm).resolve_left hk
        linarith
    · simp
    · next j k hj hk =>
      obtain ⟨u, w, e, hargs, he, hiff⟩ := spec_eq hspec
      obtain ⟨_, x, y, _, _, hxy, hj⟩ := spec_wordLt (spec_find hp hM hj)
      obtain ⟨_, y', x', _, _, hyx, hk⟩ := spec_wordLt (spec_find hp hM hk)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs hxy hyx
      rw [hxy.1, hxy.2] at hargs
      rw [hxy.1, hxy.2] at hyx
      obtain ⟨rfl, rfl⟩ := wordValue_inj hyx.1
      obtain ⟨_, rfl⟩ := wordValue_inj hyx.2
      rw [← hargs.1, ← hargs.2] at hiff
      have hiff : e = true ↔ x = y :=
        hiff.trans ⟨fun h => (wordValue_inj h).2, fun h => by rw [h]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Holds,
        exists_eq_or_imp, exists_eq_left, hbool he, hbool hj, hbool hk, decide_eq_true_eq,
        decide_eq_false_iff_not]
      rcases lt_trichotomy x y with h | h | h <;> cases e <;> simp_all [not_lt_of_gt]
    · simp
    · split
      · next hj => exact difference_sound hp hM hspec hj
      · simp
    · simp
    · next w hw =>
      split
      · next h =>
        obtain ⟨u, v, e, hargs, he, hiff⟩ := spec_eq hspec
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left,
          hbool he, hiff, ← hargs.1, ← hargs.2]
        exact eq_of_sums hp hM hw (spec_eq_typeof hspec) h
      · split
        · next h =>
          obtain ⟨u, v, e, hargs, he, hiff⟩ := spec_eq hspec
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left,
            hbool he]
          rw [← Bool.not_eq_true, hiff, ← hargs.1, ← hargs.2]
          exact ne_of_sums hp hM hw h.1 h.2
        · simp
    · simp
    · next x m s ha hb =>
      split
      · next w hx =>
        split
        · next h =>
          obtain ⟨rfl, h⟩ := h
          obtain ⟨u, w, e, hargs, he, hiff⟩ := spec_eq hspec
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left,
            hbool he, hiff, ← hargs.1, ← hargs.2]
          exact wordToInt_eq_mod hp hM ha hb hx h
        · simp
      · simp
    · simp
    · next h =>
      obtain ⟨u, w, e, hargs, he, hiff⟩ := spec_eq hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left,
        hbool he, hiff, ← hargs.1, ← hargs.2]
      exact eq_of_polynomial hp hM h.1 h.2.1 h.2.2
    · split
      · next h =>
        obtain ⟨u, w, e, hargs, he, hiff⟩ := spec_eq hspec
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left,
          hbool he]
        rw [← Bool.not_eq_true, hiff, ← hargs.1, ← hargs.2]
        intro hab
        have := Linear.eval_of_terms (numOf (p.den M)) h.2.1
        rw [difference_eq hp hM rfl, numOf, numOf, hab, sub_self] at this
        exact h.2.2 this.symm
      · simp
    · next hb =>
      split
      · next h =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        exact unfold_sound hp hM hspec hb h
      · simp
    · simp
  · next a b =>
    split
    · next h =>
      obtain ⟨x, y, hxy, hi⟩ := spec_le hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy
      have := Linear.eval_of_terms (numOf (p.den M)) h
      rw [difference_eq hp hM rfl, numOf_numeral hxy.1, numOf_numeral hxy.2] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left,
        hbool hi]
      exact decide_eq_decide.2 (by omega)
    · simp
  · next a b =>
    split
    · next h =>
      obtain ⟨x, y, c, hxy, hi, hc⟩ := spec_realLe hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy
      obtain ⟨k, hk, hdiff⟩ := realDifference_eq hp hM (t := p.tables) rfl a b
      rw [Problem.tables] at hdiff
      rw [Linear.evalReal_of_isEmpty _ (List.isEmpty_iff.2 h), realOf_real hxy.1,
        realOf_real hxy.2] at hdiff
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left,
        hbool hi]
      rw [Bool.eq_iff_iff, hc, decide_eq_true_eq, ← sub_nonneg, ← mul_nonneg_iff_of_pos_left hk,
        ← hdiff]
      exact_mod_cast Iff.rfl
    · simp
  · next a b =>
    split
    · next h =>
      obtain ⟨w, x, y, hx, hy, hxy, hi⟩ := spec_wordLt hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy
      have := Linear.eval_of_terms (numOf (p.den M)) h
      rw [difference_eq hp hM rfl, numOf_word hxy.1 hx, numOf_word hxy.2 hy] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left,
        hbool hi]
      exact decide_eq_decide.2 (by omega)
    · simp
  · next w a b =>
    split
    · next e he =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨n, hn, u, hu, s, hs, he⟩ := he
      obtain ⟨x, y, hx, hy, hxy, hi⟩ := spec_wordBinary hspec
      obtain ⟨x', y', _, _, hxy', hn⟩ := spec_wordBinary (spec_find hp hM hn)
      obtain ⟨r, m, _, _, hrm, hu⟩ := spec_wordBinary (spec_find hp hM hu)
      obtain ⟨x'', y'', _, _, hxy'', hs⟩ := spec_wordBinary (spec_find hp hM hs)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy hxy' hxy'' hrm
      obtain ⟨_, rfl⟩ := wordValue_inj (hxy.1.symm.trans hxy'.1)
      obtain ⟨_, rfl⟩ := wordValue_inj (hxy.2.symm.trans hxy'.2)
      obtain ⟨_, rfl⟩ := wordValue_inj (hxy.1.symm.trans hxy''.1)
      obtain ⟨_, rfl⟩ := wordValue_inj (hxy.2.symm.trans hxy''.2)
      obtain ⟨_, rfl⟩ := wordValue_inj (hi.symm.trans hrm.1)
      obtain ⟨_, rfl⟩ := wordValue_inj (hn.symm.trans hrm.2)
      refine equation_true (spec_find hp hM he) ?_
      simp only [hu, hs, WordBinary.apply, Nat.add_mod_mod, Nat.mod_add_mod, or_add_and]
    · simp
  · next w a b =>
    split
    · next e he =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨n, hn, d, hd, u, hu, s, hs, he⟩ := he
      obtain ⟨x, y, hx, hy, hxy, hi⟩ := spec_wordBinary hspec
      obtain ⟨x', y', _, _, hxy', hn⟩ := spec_wordBinary (spec_find hp hM hn)
      obtain ⟨m, m', _, _, hmm, hd⟩ := spec_wordBinary (spec_find hp hM hd)
      obtain ⟨r, m'', _, _, hrm, hu⟩ := spec_wordBinary (spec_find hp hM hu)
      obtain ⟨x'', y'', _, _, hxy'', hs⟩ := spec_wordBinary (spec_find hp hM hs)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy hxy' hxy'' hrm hmm
      obtain ⟨_, rfl⟩ := wordValue_inj (hxy.1.symm.trans hxy'.1)
      obtain ⟨_, rfl⟩ := wordValue_inj (hxy.2.symm.trans hxy'.2)
      obtain ⟨_, rfl⟩ := wordValue_inj (hxy.1.symm.trans hxy''.1)
      obtain ⟨_, rfl⟩ := wordValue_inj (hxy.2.symm.trans hxy''.2)
      obtain ⟨_, rfl⟩ := wordValue_inj (hn.symm.trans hmm.1)
      obtain ⟨_, rfl⟩ := wordValue_inj (hn.symm.trans hmm.2)
      obtain ⟨_, rfl⟩ := wordValue_inj (hi.symm.trans hrm.1)
      obtain ⟨_, rfl⟩ := wordValue_inj (hd.symm.trans hrm.2)
      refine equation_true (spec_find hp hM he) ?_
      simp only [hu, hs, WordBinary.apply, Nat.add_mod_mod, Nat.mod_add_mod, xor_add_and]
    · simp
  -- Sums in which nothing is carried.
  · next w a b =>
    obtain ⟨x, y, hx, hy, hxy, hi⟩ := spec_wordBinary hspec
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy
    rw [List.forall_mem_append]
    refine ⟨disjointCovers_sound hp hM fun o v ho hv h => ?_, ?_⟩
    · obtain ⟨x', y', _, _, hxy', ho⟩ := spec_wordBinary (spec_find hp hM ho)
      obtain ⟨x'', y'', _, _, hxy'', hv⟩ := spec_wordBinary (spec_find hp hM hv)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy' hxy''
      obtain ⟨_, rfl⟩ := wordValue_inj (hxy.1.symm.trans hxy'.1)
      obtain ⟨_, rfl⟩ := wordValue_inj (hxy.2.symm.trans hxy'.2)
      obtain ⟨_, rfl⟩ := wordValue_inj (hxy.1.symm.trans hxy''.1)
      obtain ⟨_, rfl⟩ := wordValue_inj (hxy.2.symm.trans hxy''.2)
      obtain ⟨_, h⟩ := wordValue_inj (ho.symm.trans h)
      rw [WordBinary.apply, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)] at h
      have key := or_add_and x y
      rw [h, Nat.add_zero] at key
      simp only [hi, hv, WordBinary.apply, key]
    · split
      · next v c hb =>
        split
        · next hw =>
          subst hw
          refine disjointCovers_sound hp hM fun o u ho hu h => ?_
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho hu
          obtain ⟨na, hna, ho⟩ := ho
          obtain ⟨nc, hnc, hu⟩ := hu
          obtain ⟨z, hz, hc, hbz⟩ := spec_wordUnary (spec_node hp hM hb)
          obtain ⟨x', _, ha', hna⟩ := spec_wordNot (spec_find hp hM hna)
          obtain ⟨z', _, hc', hnc⟩ := spec_wordNot (spec_find hp hM hnc)
          obtain ⟨q, r, _, _, hqr, ho⟩ := spec_wordBinary (spec_find hp hM ho)
          obtain ⟨q', r', _, _, hqr', hu⟩ := spec_wordBinary (spec_find hp hM hu)
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hc ha' hc' hqr hqr'
          obtain ⟨_, rfl⟩ := wordValue_inj (hxy.1.symm.trans ha')
          obtain ⟨_, rfl⟩ := wordValue_inj (hc.symm.trans hc')
          obtain ⟨_, rfl⟩ := wordValue_inj (hc.symm.trans hqr.1)
          obtain ⟨_, rfl⟩ := wordValue_inj (hna.symm.trans hqr.2)
          obtain ⟨_, rfl⟩ := wordValue_inj (hxy.1.symm.trans hqr'.1)
          obtain ⟨_, rfl⟩ := wordValue_inj (hnc.symm.trans hqr'.2)
          obtain ⟨_, rfl⟩ := wordValue_inj (hxy.2.symm.trans hbz)
          obtain ⟨_, h⟩ := wordValue_inj (ho.symm.trans h)
          rw [WordBinary.apply, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hz)] at h
          rw [hi, hu]
          simp only [WordBinary.apply, WordUnary.apply, Nat.add_mod_mod]
          rw [add_neg_of_and_not hx hz h,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)]
        · simp
      · simp
  -- The lowest bit that is one, and the highest one.
  · next w a =>
    split
    · next n hn =>
      obtain ⟨x, hx, hargs, hi⟩ := spec_wordUnary hspec
      obtain ⟨x', y, _, hy, hxy, hn⟩ := spec_wordBinary (spec_find hp hM hn)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs hxy
      obtain ⟨_, rfl⟩ := wordValue_inj (hargs.symm.trans hxy.1)
      obtain ⟨_, rfl⟩ := wordValue_inj (hi.symm.trans hxy.2)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, holds_cons, holds_nil,
        mem_point_word hx hargs, mem_isBit (Nat.mod_lt _ (Nat.two_pow_pos w)) hn]
      by_cases h0 : x = 0
      · simp [h0]
      · right
        have hlt := lowestFrom_lt hx h0
        have hw := Nat.lt_two_pow_self (n := w)
        rw [WordUnary.apply, WordBinary.apply, Nat.mod_eq_of_lt (a := lowestFrom x 0 w) (by omega),
          ite_eq_left hlt, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx),
          Nat.testBit_div_two_pow, Nat.zero_add]
        exact testBit_lowestFrom x w 0 (by omega)
    · simp
  · next w a =>
    split
    · next n hn =>
      obtain ⟨x, hx, hargs, hi⟩ := spec_wordUnary hspec
      obtain ⟨x', y, _, hy, hxy, hn⟩ := spec_wordBinary (spec_find hp hM hn)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs hxy
      obtain ⟨_, rfl⟩ := wordValue_inj (hargs.symm.trans hxy.1)
      obtain ⟨_, rfl⟩ := wordValue_inj (hi.symm.trans hxy.2)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, holds_cons, holds_nil,
        mem_point_word hx hargs, mem_isBit (Nat.mod_lt _ (Nat.two_pow_pos w)) hn]
      by_cases h0 : x = 0
      · simp [h0]
      · right
        rw [WordUnary.apply, WordBinary.apply, Nat.mod_eq_of_lt (log2_lt_two_pow hx),
          ite_eq_left ((Nat.log2_lt h0).2 hx),
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx),
          Nat.testBit_div_two_pow, Nat.zero_add]
        exact Nat.testBit_log2 h0
    · simp
  · next k a =>
    split
    · next e he =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨m, hm, q, hq, t, ht, d, hd, he⟩ := he
      obtain ⟨x, _, hx, hi⟩ := spec_mod hspec
      have hm := spec_int (spec_find hp hM hm)
      obtain ⟨x', _, hx', hq⟩ := spec_div (spec_find hp hM hq)
      obtain ⟨m', q', hmq, ht⟩ := spec_mul (spec_find hp hM ht)
      obtain ⟨x'', t', hat, hd⟩ := spec_add (spec_find hp hM hd)
      obtain ⟨u, w, b, huw, he, hiff⟩ := spec_eq (spec_find hp hM he)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx hx' hmq hat huw
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left, he,
        Dom.mem_bool]
      rw [hiff, ← huw.1, ← huw.2, hi, hd]
      rw [hx, SmtValue.Numeral.injEq] at hx' hat
      rw [hm, hq, SmtValue.Numeral.injEq, SmtValue.Numeral.injEq] at hmq
      rw [ht, SmtValue.Numeral.injEq] at hat
      rw [← hat.1, ← hat.2, ← hmq.1, ← hmq.2, ← hx', Int.emod_def]
      ring_nf
    · simp
  · next a b =>
    obtain ⟨x, y, z, hxy, hi, hz⟩ := spec_quotient hspec
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy
    split
    · next k hk =>
      obtain ⟨hk, hb⟩ := literalAt_eq hk
      have hb := spec_int (spec_node hp hM hb)
      refine equation_sound hp hM fun j hj => ?_
      obtain ⟨x', _, hx', hj⟩ := spec_div (spec_find hp hM hj)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx'
      obtain rfl := SmtValue.Numeral.inj (hb.symm.trans hxy.2)
      obtain rfl := SmtValue.Numeral.inj (hx'.symm.trans hxy.1)
      rw [hi, hj, hz hk]
    · split
      · next e he =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨m, hm, r, hr, t, ht, he⟩ := he
        have he := division_sound hp hM hxy.1 hxy.2 hi hz hm hr ht he
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Holds,
          exists_eq_or_imp, exists_eq_left, hxy.2, Dom.mem_atMost, Dom.mem_atLeast]
        by_cases hy : y = 0
        · simp [hy]
        · simp [he hy, Dom.mem_bool]
      · simp
  · next a b =>
    obtain ⟨x, y, z, hxy, hi, hz⟩ := spec_realDiv hspec
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy
    split
    · next e he =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨m, hm, he⟩ := he
      obtain ⟨y', z', hyz, hm⟩ := spec_realMul (spec_find hp hM hm)
      obtain ⟨u, w, c, huw, he, hiff⟩ := spec_eq (spec_find hp hM he)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hyz huw
      obtain rfl := SmtValue.Real.inj (hxy.2.symm.trans hyz.1)
      obtain rfl := SmtValue.Real.inj (hi.symm.trans hyz.2)
      have he : y ≠ 0 → p.den M e = .Boolean true := fun hy => by
        rw [he, hiff.2 (by rw [← huw.1, ← huw.2, hxy.1, hm, hz hy, mul_div_cancel₀ _ hy])]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Holds,
        exists_eq_or_imp, exists_eq_left, hxy.2]
      by_cases hy : y = 0
      · subst hy
        exact ⟨.inl (Dom.mem_real_of (Span.mem_upper (by simpa using Limit.above_point (q := 0)))),
          .inl (Dom.mem_real_of (Span.mem_lower (by simpa using Limit.below_point (q := 0))))⟩
      · simp [he hy, Dom.mem_bool]
    · simp
  · split
    · next h =>
      simp only [List.mem_singleton, forall_eq]
      exact distinct_sound hp hM hspec h
    · simp
  · next a b =>
    obtain ⟨x, y, z, hxy, hi, hz⟩ := spec_remainder hspec
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy
    split
    · next k hk =>
      obtain ⟨hk, hb⟩ := literalAt_eq hk
      have hb := spec_int (spec_node hp hM hb)
      refine equation_sound hp hM fun j hj => ?_
      obtain ⟨x', _, hx', hj⟩ := spec_mod (spec_find hp hM hj)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx'
      obtain rfl := SmtValue.Numeral.inj (hb.symm.trans hxy.2)
      obtain rfl := SmtValue.Numeral.inj (hx'.symm.trans hxy.1)
      rw [hi, hj, hz hk]
    · have h0 : y ≠ 0 → 0 ≤ z := fun hy => hz hy ▸ Int.emod_nonneg _ hy
      have hlt : y ≠ 0 → z < |y| := fun hy => hz hy ▸ Int.emod_lt_abs _ hy
      simp only [List.forall_mem_append]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Holds,
          exists_eq_or_imp, exists_eq_left, hxy.2, hi, Dom.mem_atMost, Dom.mem_atLeast]
        constructor <;> by_contra! h <;> have := h0 (by omega) <;> omega
      · split
        · next j hj =>
          obtain ⟨y', z', hyz, hj⟩ := spec_le (spec_find hp hM hj)
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, hxy.2, hi,
            SmtValue.Numeral.injEq] at hyz
          obtain ⟨rfl, rfl⟩ := hyz
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds,
            exists_eq_or_imp, exists_eq_left, hxy.2, hj, Dom.mem_atMost, Dom.mem_bool,
            decide_eq_false_iff_not]
          by_contra! h
          have := hlt (by omega)
          rw [abs_of_pos (by omega)] at this
          omega
        · simp
      · split
        · next j hj =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hj
          obtain ⟨o, ho, t, ht, hj⟩ := hj
          have ho := spec_int (spec_find hp hM ho)
          obtain ⟨y', z', hyz, ht⟩ := spec_add (spec_find hp hM ht)
          obtain ⟨o', t', hot, hj⟩ := spec_le (spec_find hp hM hj)
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, hxy.2, hi, ho, ht,
            SmtValue.Numeral.injEq] at hyz hot
          obtain ⟨rfl, rfl⟩ := hyz
          obtain ⟨rfl, rfl⟩ := hot
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds,
            exists_eq_or_imp, exists_eq_left, hxy.2, hj, Dom.mem_atLeast, Dom.mem_bool,
            decide_eq_false_iff_not]
          by_contra! h
          have := hlt (by omega)
          rw [abs_of_neg (by omega)] at this
          omega
        · simp
  · exact fieldCovers_sound hp hM hspec

omit hp hM in
/-- The length of a string from those of its parts. -/
theorem node_length_sound {get : Nat → Option Linear} {name : Option Nat} {v : Nat → SmtValue} {i : Nat}
    {n : Node} (hspec : n.op.Spec (n.args.map v) (v i))
    (hget : ∀ a x, get a = some x → ∃ s : Text, v a = textValue s ∧ x.eval (numOf v) = s.length)
    (hname : ∀ j, name = some j → ∃ s : Text, v i = textValue s ∧ v j = .Numeral s.length)
    {x : Linear} (h : n.length name get = some x) :
    ∃ s : Text, v i = textValue s ∧ x.eval (numOf v) = s.length := by
  have hterm : ∀ y : Linear, name.map Linear.term = some y →
      ∃ s : Text, v i = textValue s ∧ y.eval (numOf v) = s.length := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨s, hs, hj⟩ := hname j hj
    exact ⟨s, hs, by rw [Linear.eval_term, numOf_numeral hj]⟩
  obtain ⟨op, args⟩ := n
  simp only [Node.length] at h
  split at h
  · next s =>
    obtain rfl := Option.some.inj h
    obtain ⟨vs, u, hus, _, hm, hw⟩ := spec_text hspec
    obtain rfl := List.map_eq_nil_iff.1 hus.symm
    cases hm with | value h =>
    obtain rfl := Option.some.inj h
    exact ⟨s, hw, by simp⟩
  · next a b =>
    split at h
    · next y z hy hz =>
      split at h
      · obtain rfl := Option.some.inj h
        obtain ⟨s, u, w, ha, hb, hm, hi⟩ := spec_text_two rfl hspec
        cases hm with | value h =>
        obtain rfl := Option.some.inj h
        obtain ⟨s', hs', hy⟩ := hget _ _ hy
        obtain ⟨u', hu', hz⟩ := hget _ _ hz
        obtain rfl := text_inj ha hs'
        obtain rfl := text_inj hb hu'
        refine ⟨s ++ u, hi, ?_⟩
        rw [Linear.eval_add, hy, hz, List.length_append]
        push_cast
        rfl
      · exact hterm _ h
    · exact hterm _ h
  · exact hterm _ h

omit hp hM in
theorem lengthNodes_sound {r j : Nat} (h : p.lengthNodes.getD r none = some j) :
    p.nodes[j]? = some ⟨.text .length, [r]⟩ := by
  have key : ∀ (n : Nat) (hn : n ≤ p.nodes.size) (r j : Nat),
      (Nat.fold n (init := Array.replicate p.nodes.size none) fun i h named =>
        match p.nodes[i]'(by omega) with
        | ⟨.text .length, [r]⟩ =>
          if (named.getD r none).isNone then named.setIfInBounds r (some i) else named
        | _ => named).getD r none = some j → p.nodes[j]? = some ⟨.text .length, [r]⟩ := by
    intro n
    induction n with
    | zero =>
      intro _ r j h
      simp only [Nat.fold_zero, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
      split at h <;> simp at h
    | succ n ih =>
      intro hn r j h
      rw [Nat.fold_succ] at h
      have ih := ih (by omega)
      split at h
      · next r' hr' =>
        split at h
        · rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at h
          split at h
          · next heq =>
            split at h
            · obtain rfl := Option.some.inj h
              rw [Array.getElem?_eq_getElem (by omega), hr', heq]
            · simp at h
          · rw [← Array.getD_eq_getD_getElem?] at h; exact ih _ _ h
        · exact ih _ _ h
      · exact ih _ _ h
  exact key p.nodes.size le_rfl r j h

theorem lengths_sound {i : Nat} {x : Linear} (h : p.lengths.getD i none = some x) :
    ∃ s : Text, p.den M i = textValue s ∧ x.eval (numOf (p.den M)) = s.length := by
  have key : ∀ (n : Nat) (hn : n ≤ p.nodes.size),
      (∀ i x, (Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array (Option Linear)))
        fun i h done => done.push ((p.nodes[i]'(by omega)).length (p.lengthNodes.getD i none)
          (done.getD · none))).getD i none = some x →
          ∃ s : Text, p.den M i = textValue s ∧ x.eval (numOf (p.den M)) = s.length) ∧
      (Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array (Option Linear)))
        fun i h done => done.push ((p.nodes[i]'(by omega)).length (p.lengthNodes.getD i none)
          (done.getD · none))).size = n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨hget, hsize⟩ := ih (by omega)
      rw [Nat.fold_succ]
      refine ⟨fun i x h => ?_, by rw [Array.size_push, hsize]⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push] at h
      split at h
      · next hi =>
        rw [hsize] at hi
        subst hi
        refine node_length_sound (p.spec hp hM (by omega)) hget (fun j hj => ?_) h
        have hnode := lengthNodes_sound hj
        obtain ⟨hj, heq⟩ := Array.getElem?_eq_some_iff.1 hnode
        have hspec := p.spec hp hM hj
        rw [heq] at hspec
        obtain ⟨s, u, hs, hm, hu⟩ := spec_text_one rfl hspec
        cases hm with | value h =>
        obtain rfl := Option.some.inj h
        exact ⟨s, hs, hu⟩
      · rw [← Array.getD_eq_getD_getElem?] at h; exact hget i x h
  exact (key p.nodes.size le_rfl).1 i x h

/-- What the axioms about strings use agrees with the values of the nodes. -/
theorem textTables_right : (p.tables.text p).Right (p.den M) where
  node i n h := by
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 h
    exact p.spec hp hM hi
  linear i := linears_sound (fun i hi => p.spec hp hM (i := i) hi) i
  length i x h := lengths_sound hp hM h
  int i h := eq_numeral_of_typeof (Problem.typeof_den hM h)
  string i h := by
    obtain ⟨s, _, hs⟩ := eq_text_of_typeof (Problem.typeof_den hM h)
    exact ⟨s, hs⟩
  valid i s h := by
    refine valid_of_typeof fun hnone => ?_
    by_cases hi : i < p.nodes.size
    · obtain ⟨s', hs'⟩ := Problem.exists_sortOf hp hi
      have := Problem.typeof_den hM hs'
      rw [h, hnone] at this
      exact s'.toSmt_ne_none this.symm
    · rw [Problem.den, Problem.term, Problem.terms,
        Problem.fold_getD_of_le _ _ _ (Nat.le_of_not_lt hi)] at h
      change __smtx_model_eval M .None = _ at h
      simp [textValue, __smtx_model_eval] at h

theorem Axiom.covers_sound {index : Index} {known : Option Known}
    (hknown : ∀ k, known = some k → k.Right p M) (a : Axiom) :
    ∀ c ∈ a.covers p p.tables index known, Holds c (p.den M) := by
  have given : ∀ c ∈ (match known with
      | some k => k.covers p p.tables.sorts a
      | none => []), Holds c (p.den M) := by
    cases known with
    | none => simp
    | some k => exact Known.covers_sound hp hM (hknown k rfl) a
  cases a with
  | node i =>
    simp only [Axiom.covers]
    split
    · next n hn =>
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 hn
      exact axiomsOf_sound hp hM hi
    · simp
  | «instance» i =>
    intro c hc
    simp only [Axiom.covers, List.mem_map] at hc
    obtain ⟨c, hc, rfl⟩ := hc
    obtain ⟨l, hl, hval⟩ := i.covers_sound hp hM c hc
    exact ⟨(l.1, .bool l.2), List.mem_map_of_mem hl, by rw [hval]; exact Dom.mem_bool.2 rfl⟩
  | position b => exact b.covers_sound hp hM
  | combine w e others => exact combineCovers_sound hp hM
  | element e => exact e.covers_sound hp hM
  | text a atoms => exact a.covers_sound (textTables_right hp hM) atoms
  | value | row | default | entry | elsewhere | finite => exact given

end

end Eremos.Cover
