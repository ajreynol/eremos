import Eremos.Cover.Axioms
import EremosProofs.Bridge
import EremosProofs.Linear
import EremosProofs.Polynomial
import EremosProofs.Quantifier
import EremosProofs.Rules

/-!
# New terms change nothing, and the axioms hold

* `true_extend`: a model of a problem is a model of the problem with more nodes.
* `Axiom.covers_sound`: every axiom holds in every model.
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

/-- Some term has a value in its domain. -/
def Holds (c : Cover) (v : Nat → SmtValue) : Prop := ∃ l ∈ c, v l.1 ∈ l.2

section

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
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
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
      obtain ⟨w, x, y, hx, hy, hxy, hi⟩ := spec_wordLt hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy
      have := Linear.eval_of_terms (numOf (p.den M)) h
      rw [difference_eq hp hM rfl, numOf_word hxy.1 hx, numOf_word hxy.2 hy] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Holds, exists_eq_left,
        hbool hi]
      exact decide_eq_decide.2 (by omega)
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
  · simp

theorem Axiom.covers_sound {index : Index} (a : Axiom) :
    ∀ c ∈ a.covers p p.tables index, Holds c (p.den M) := by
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

end

end Eremos.Cover
