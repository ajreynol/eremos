import Eremos.Cover.Axioms
import EremosProofs.Linear
import EremosProofs.Rules
import Mathlib.Data.Nat.Bitwise

/-!
# Bits at a position

Bit `j` of a bit-vector `u` is the lowest bit of `u >> j`. `Position.covers_sound` shows that what
`Eremos/Cover/Axioms.lean` says about such bits holds in every model. The first part is about
numbers, and the second one about nodes.
-/

namespace Eremos.Cover

open Smtm

/-! ## Numbers -/

theorem eq_of_modEq {w x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (h : (x : Int) ≡ y [ZMOD (2 ^ w : Nat)]) : x = y := by
  have := Int.natCast_modEq_iff.1 h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem testBit_high {w x k : Nat} (hx : x < 2 ^ w) (hk : w ≤ k) : x.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))

theorem lowestFrom_zero (n k : Nat) : lowestFrom 0 k n = k + n := by
  induction n generalizing k with
  | zero => simp [lowestFrom]
  | succ n ih => rw [lowestFrom, ih]; simp; omega

/-- The bits of `a - 1`. -/
theorem testBit_pred {w x a : Nat} (hx : x < 2 ^ w) (ha : a < 2 ^ w)
    (h : (x : Int) ≡ a - 1 [ZMOD (2 ^ w : Nat)]) (k : Nat) :
    x.testBit k = if k < lowestFrom a 0 w then true
      else if k = lowestFrom a 0 w then false else a.testBit k := by
  have hpos := Nat.two_pow_pos w
  by_cases h0 : a = 0
  · subst h0
    obtain rfl : x = 2 ^ w - 1 := eq_of_modEq hx (by omega) (h.trans (by
      rw [Nat.cast_sub hpos]
      exact (Int.modEq_iff_dvd.2 ⟨1, by push_cast; ring⟩)))
    rw [lowestFrom_zero, Nat.testBit_two_pow_sub_one]
    split
    · simp; omega
    · simp; omega
  · obtain rfl : x = a - 1 := eq_of_modEq hx (by omega) (by rw [Nat.cast_sub (by omega)]; exact h)
    have hlt := lowestFrom_lt ha h0
    have hone := testBit_lowestFrom a w 0 (by omega)
    have hzero := testBit_of_lt_lowestFrom a w 0
    generalize lowestFrom a 0 w = l at *
    -- The number is a multiple of `2 ^ (l + 1)` and `2 ^ l`.
    have hmod : a % 2 ^ l = 0 := Nat.eq_of_testBit_eq fun j => by
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hj : j < l
      · simp [hzero j (Nat.zero_le _) hj]
      · simp [hj]
    have hdiv : a / 2 ^ l % 2 = 1 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using hone
    have hl := Nat.two_pow_pos l
    have hpow : 2 ^ (l + 1) = 2 ^ l * 2 := Nat.pow_succ ..
    have heq : a = 2 ^ (l + 1) * (a / 2 ^ l / 2) + 2 ^ l := by
      have h1 := Nat.div_add_mod a (2 ^ l)
      have h2 := Nat.div_add_mod (a / 2 ^ l) 2
      rw [hmod] at h1
      rw [hdiv] at h2
      rw [hpow, Nat.mul_assoc]
      calc a = 2 ^ l * (a / 2 ^ l) := by omega
        _ = 2 ^ l * (2 * (a / 2 ^ l / 2) + 1) := by rw [h2]
        _ = _ := by ring
    generalize a / 2 ^ l / 2 = q at heq
    have hpred : a - 1 = 2 ^ (l + 1) * q + (2 ^ l - 1) := by omega
    rw [hpred, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_sub_one]
    by_cases h1 : k < l
    · simp [h1, show k < l + 1 by omega]
    · by_cases h2 : k = l
      · simp [h2]
      · rw [heq, Nat.testBit_two_pow_mul_add _ (by omega)]
        simp [h1, h2, show ¬ k < l + 1 by omega]

/-- The bits of `-1 - a`. -/
theorem testBit_inverted {w x a : Nat} (hx : x < 2 ^ w) (ha : a < 2 ^ w)
    (h : (x : Int) ≡ -1 - a [ZMOD (2 ^ w : Nat)]) (k : Nat) :
    x.testBit k = (decide (k < w) && !a.testBit k) := by
  obtain rfl : x = 2 ^ w - (a + 1) := eq_of_modEq hx (by omega) (h.trans (by
    rw [Nat.cast_sub (by omega)]
    exact Int.modEq_iff_dvd.2 ⟨1, by push_cast; ring⟩))
  exact Nat.testBit_two_pow_sub_succ ha k

/-- The bits of `-a`. -/
theorem testBit_negated {w x a : Nat} (hx : x < 2 ^ w) (ha : a < 2 ^ w)
    (h : (x : Int) ≡ -a [ZMOD (2 ^ w : Nat)]) (k : Nat) :
    x.testBit k = (decide (k < w) && !if k < lowestFrom a 0 w then true
      else if k = lowestFrom a 0 w then false else a.testBit k) := by
  have hpos := Nat.two_pow_pos w
  -- The bit-vector `a - 1`.
  have hm : ((((a : Int) - 1) % (2 ^ w : Nat)).toNat : Int) = ((a : Int) - 1) % (2 ^ w : Nat) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hy : (((a : Int) - 1) % (2 ^ w : Nat)).toNat < 2 ^ w := by
    have := Int.emod_lt_of_pos ((a : Int) - 1) (b := (2 ^ w : Nat)) (by omega)
    omega
  have hpred : ((((a : Int) - 1) % (2 ^ w : Nat)).toNat : Int) ≡ a - 1 [ZMOD (2 ^ w : Nat)] := by
    rw [hm]; exact Int.mod_modEq _ _
  rw [← testBit_pred hy ha hpred k]
  refine testBit_inverted hx hy (h.trans ?_) k
  have := (Int.ModEq.refl (n := (2 ^ w : Nat)) (-1)).sub hpred
  exact (this.trans (by rw [show (-1 : Int) - (a - 1) = -a by ring])).symm

/-- The bits of `a * 2 ^ s`. -/
theorem testBit_scaled {w x a s : Nat} (hx : x < 2 ^ w)
    (h : (x : Int) ≡ (2 ^ s : Nat) * a [ZMOD (2 ^ w : Nat)]) (k : Nat) :
    x.testBit k = (decide (k < w) && (decide (s ≤ k) && a.testBit (k - s))) := by
  obtain rfl : x = a * 2 ^ s % 2 ^ w := eq_of_modEq hx (Nat.mod_lt _ (Nat.two_pow_pos w)) (by
    rw [Int.natCast_mod]
    refine h.trans ?_
    rw [show ((a * 2 ^ s : Nat) : Int) = (2 ^ s : Nat) * a by push_cast; ring]
    exact (Int.mod_modEq _ _).symm)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow]

/-- Bit-vectors compare as the bits at the highest position at which they differ. -/
theorem lt_iff_testBit {x y : Nat} (h : x ^^^ y ≠ 0) :
    (x < y ↔ y.testBit (x ^^^ y).log2 = true) ∧ (x < y ↔ x.testBit (x ^^^ y).log2 = false) := by
  have hdiff := Nat.testBit_log2 h
  have hsame : ∀ j, (x ^^^ y).log2 < j → x.testBit j = y.testBit j := fun j hj => by
    have := Nat.testBit_lt_two_pow (x := x ^^^ y) (i := j) ((Nat.log2_lt h).1 hj)
    rw [Nat.testBit_xor] at this
    simpa using this
  rw [Nat.testBit_xor] at hdiff
  cases hx : x.testBit (x ^^^ y).log2 <;> cases hy : y.testBit (x ^^^ y).log2 <;>
    simp only [hx, hy, Bool.xor_self, Bool.false_eq_true] at hdiff
  · have := Nat.lt_of_testBit _ hx hy hsame
    simp [this]
  · have := Nat.lt_of_testBit _ hy hx fun j hj => (hsame j hj).symm
    simp [Nat.le_of_lt this]

theorem or_add_and (x y : Nat) : (x ||| y) + (x &&& y) = x + y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases h0 : x = 0
    · simp [h0]
    · have ih := ih (x / 2) (by omega) (y / 2)
      rw [← Nat.or_div_two, ← Nat.and_div_two] at ih
      have h1 := Nat.or_mod_two_eq_one (a := x) (b := y)
      have h2 := Nat.and_mod_two_eq_one (a := x) (b := y)
      omega

theorem xor_add_and (x y : Nat) : (x ^^^ y) + ((x &&& y) + (x &&& y)) = x + y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases h0 : x = 0
    · simp [h0]
    · have ih := ih (x / 2) (by omega) (y / 2)
      rw [← Nat.xor_div_two, ← Nat.and_div_two] at ih
      have h1 := Nat.xor_mod_two_eq_one (a := x) (b := y)
      have h2 := Nat.and_mod_two_eq_one (a := x) (b := y)
      omega

/-- If every bit of `y` is one of `x`, then the difference has the others of `x`. -/
theorem add_neg_of_and_not {w x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (h : y &&& (2 ^ w - 1 - x) = 0) :
    (x + (2 ^ w - y)) % 2 ^ w = x &&& (2 ^ w - 1 - y) := by
  have flip : ∀ z k, z < 2 ^ w → (2 ^ w - 1 - z).testBit k = (decide (k < w) && !z.testBit k) := by
    intro z k hz
    rw [show 2 ^ w - 1 - z = 2 ^ w - (z + 1) by omega]
    exact Nat.testBit_two_pow_sub_succ hz k
  have hxy : x &&& y = y := Nat.eq_of_testBit_eq fun k => by
    have hk := congrArg (·.testBit k) h
    simp only [Nat.testBit_and, flip x k hx, Nat.zero_testBit] at hk ⊢
    by_cases hw : k < w
    · revert hk; cases x.testBit k <;> cases y.testBit k <;> simp [hw]
    · simp [testBit_high hx (Nat.le_of_not_lt hw), testBit_high hy (Nat.le_of_not_lt hw)]
  have hor : (x &&& (2 ^ w - 1 - y)) ||| y = x := Nat.eq_of_testBit_eq fun k => by
    have hk := congrArg (·.testBit k) hxy
    simp only [Nat.testBit_or, Nat.testBit_and, flip y k hy] at hk ⊢
    by_cases hw : k < w
    · revert hk; cases x.testBit k <;> cases y.testBit k <;> simp [hw]
    · simp [testBit_high hx (Nat.le_of_not_lt hw), testBit_high hy (Nat.le_of_not_lt hw)]
  have hand : (x &&& (2 ^ w - 1 - y)) &&& y = 0 := Nat.eq_of_testBit_eq fun k => by
    simp only [Nat.testBit_and, flip y k hy, Nat.zero_testBit]
    cases y.testBit k <;> simp
  have hsum := or_add_and (x &&& (2 ^ w - 1 - y)) y
  rw [hor, hand] at hsum
  rw [show x + (2 ^ w - y) = (x &&& (2 ^ w - 1 - y)) + 2 ^ w by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)]

/-! ## Nodes -/

/-- Some term has a value in its domain. -/
def Holds (c : Cover) (v : Nat → SmtValue) : Prop := ∃ l ∈ c, v l.1 ∈ l.2

theorem holds_nil {v : Nat → SmtValue} : Holds [] v ↔ False := by simp [Holds]

theorem holds_cons {l : Nat × Dom} {c : Cover} {v : Nat → SmtValue} :
    Holds (l :: c) v ↔ v l.1 ∈ l.2 ∨ Holds c v := by simp [Holds]

theorem spec_wordBinary {f : WordBinary} {w : Nat} {us : List SmtValue} {r : SmtValue}
    (h : Op.Spec (.wordBinary f w) us r) :
    ∃ x y, x < 2 ^ w ∧ y < 2 ^ w ∧ us = [wordValue w x, wordValue w y] ∧
      r = wordValue w (f.apply w x y % 2 ^ w) := by
  cases h with | wordBinary hx hy => exact ⟨_, _, hx, hy, rfl, rfl⟩

theorem spec_wordUnary {f : WordUnary} {w : Nat} {us : List SmtValue} {r : SmtValue}
    (h : Op.Spec (.wordUnary f w) us r) :
    ∃ x, x < 2 ^ w ∧ us = [wordValue w x] ∧ r = wordValue w (f.apply w x % 2 ^ w) := by
  cases h with | wordUnary hx => exact ⟨_, hx, rfl, rfl⟩

/-- What a node is that stands for a bit: bit `y` of a number `x`. -/
structure IsBit (v : Nat → SmtValue) (n w u j x y : Nat) : Prop where
  hx : x < 2 ^ w
  hy : y < 2 ^ w
  hu : v u = wordValue w x
  hj : v j = wordValue w y
  mem : ∀ b, v (isBit b n).1 ∈ (isBit b n).2 ↔ x.testBit y = b

section

variable {v : Nat → SmtValue}

theorem mem_isBit {n w x : Nat} (hx : x < 2 ^ w) (h : v n = wordValue w x) (b : Bool) :
    v (isBit b n).1 ∈ (isBit b n).2 ↔ x.testBit 0 = b := by
  have hn := num?_wordValue hx
  have hone : ∀ k, Nat.testBit 1 k = decide (k = 0) := fun k => by
    cases k <;> simp [Nat.testBit_add_one]
  simp only [isBit, h]
  constructor
  · intro hm
    have := (Dom.allows_of_mem hn hm).2 0
    cases b <;> simpa using this
  · rintro rfl
    refine Dom.mem_of_allows hn ⟨Itv.mem_top _, fun k => ?_⟩
    rw [Int.toNat_natCast]
    cases h0 : x.testBit 0 <;> by_cases hk : k = 0 <;> simp_all

theorem mem_atLeast_word {j w y : Nat} {k : Int} (hy : y < 2 ^ w) (h : v j = wordValue w y) :
    v j ∈ Dom.num (.atLeast k) ↔ k ≤ y := by
  have hn := num?_wordValue hy
  rw [h]
  exact ⟨fun hm => Itv.mem_atLeast.1 (Dom.mem_itv hn hm), fun hm =>
    Dom.mem_num_of hn (Itv.mem_atLeast.2 hm)⟩

theorem mem_atMost_word {j w y : Nat} {k : Int} (hy : y < 2 ^ w) (h : v j = wordValue w y) :
    v j ∈ Dom.num (.atMost k) ↔ y ≤ k := by
  have hn := num?_wordValue hy
  rw [h]
  exact ⟨fun hm => Itv.mem_atMost.1 (Dom.mem_itv hn hm), fun hm =>
    Dom.mem_num_of hn (Itv.mem_atMost.2 hm)⟩

theorem mem_point_word {j w y : Nat} {k : Int} (hy : y < 2 ^ w) (h : v j = wordValue w y) :
    v j ∈ Dom.num (.point k) ↔ y = k := by
  have hn := num?_wordValue hy
  rw [h]
  exact ⟨fun hm => Itv.mem_point.1 (Dom.mem_itv hn hm), fun hm =>
    Dom.mem_num_of hn (Itv.mem_point.2 hm)⟩

end

section

variable {p : Problem} (hp : p.wellFormed = true) {M : SmtModel} (hM : model_wf M)
include hp hM

theorem bit_spec {n w u j : Nat} (h : bitAt p n = some (w, u, j)) :
    ∃ x y, IsBit (p.den M) n w u j x y := by
  unfold bitAt at h
  split at h
  · next hn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨x, y, hx, hy, hargs, hn⟩ := spec_wordBinary (spec_node hp hM hn)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    refine ⟨x, y, hx, hy, hargs.1, hargs.2, fun b => ?_⟩
    rw [mem_isBit (Nat.mod_lt _ (Nat.two_pow_pos _)) hn b, Nat.testBit_mod_two_pow]
    suffices (decide (0 < _) && (WordBinary.lshr.apply _ x y).testBit 0) = x.testBit y by rw [this]
    rw [WordBinary.apply]
    split
    · next h =>
      simp only [show 0 < _ from Nat.zero_lt_of_lt h, decide_true, Bool.true_and,
        Nat.testBit_div_two_pow, Nat.zero_add]
    · next h => simp [testBit_high hx (Nat.le_of_not_lt h)]
  · simp at h

/-- The same bit of the same term, if one of them is known already. -/
theorem bit_spec_of {n w u j x y : Nat} (h : bitAt p n = some (w, u, j))
    (hu : p.den M u = wordValue w x) (hj : p.den M j = wordValue w y) :
    IsBit (p.den M) n w u j x y := by
  obtain ⟨x', y', h⟩ := bit_spec hp hM h
  obtain ⟨_, rfl⟩ := wordValue_inj (hu.symm.trans h.hu)
  obtain ⟨_, rfl⟩ := wordValue_inj (hj.symm.trans h.hj)
  exact h

theorem less_spec {lt a b w x y : Nat} (h : p.nodes[lt]? = some ⟨.wordLt, [a, b]⟩)
    (ha : p.den M a = wordValue w x) (hb : p.den M b = wordValue w y) (c : Bool) :
    p.den M lt ∈ Dom.bool c ↔ decide (x < y) = c := by
  obtain ⟨_, x', y', _, _, hargs, h⟩ := spec_wordLt (spec_node hp hM h)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
  obtain ⟨_, rfl⟩ := wordValue_inj (ha.symm.trans hargs.1)
  obtain ⟨_, rfl⟩ := wordValue_inj (hb.symm.trans hargs.2)
  rw [h, Dom.mem_bool]

theorem sum_spec {a w x : Nat} (hx : x < 2 ^ w) (h : p.den M a = wordValue w x) :
    ((p.sums p.linears).getD a (.term a)).eval (numOf (p.den M)) ≡ x [ZMOD (2 ^ w : Nat)] :=
  sums_sound (fun _ hi => p.spec hp hM hi) a w x h hx

/-- What it means that a node is an expression modulo `2 ^ w`. -/
theorem equals_spec {a w x : Nat} (hx : x < 2 ^ w) (h : p.den M a = wordValue w x) {e : Linear}
    (he : (((p.sums p.linears).getD a (.term a)).sub e).wrap w = {}) :
    (x : Int) ≡ e.eval (numOf (p.den M)) [ZMOD (2 ^ w : Nat)] := by
  have h1 := Linear.eval_wrap (f := numOf (p.den M)) w (((p.sums p.linears).getD a (.term a)).sub e)
  rw [he, Linear.eval_sub, Linear.eval_const] at h1
  have h2 := (Int.modEq_iff_dvd.1 h1)
  exact (sum_spec hp hM hx h).symm.trans (Int.modEq_iff_dvd.2 (by simpa using dvd_neg.2 h2))

theorem literal_spec {k c w x : Nat} (hx : x < 2 ^ w) (h : p.den M k = wordValue w x)
    (hk : (if (p.linears.getD k (.term k)).terms = [] ∧ 0 ≤ (p.linears.getD k (.term k)).const then
      some (p.linears.getD k (.term k)).const.toNat else none) = some c) : x = c := by
  split at hk
  · next hc =>
    have h1 := linears_sound (fun _ hi => p.spec hp hM hi) k
    rw [Linear.eval_of_terms _ hc.1, numOf_word h hx] at h1
    simp only [Option.some.injEq] at hk
    omega
  · simp at hk

/-- What a comparison means if one side is known. -/
theorem less_left {lt a b w x : Nat} (h : p.nodes[lt]? = some ⟨.wordLt, [a, b]⟩)
    (ha : p.den M a = wordValue w x) :
    ∃ y, y < 2 ^ w ∧ p.den M b = wordValue w y ∧
      ∀ c, p.den M lt ∈ Dom.bool c ↔ decide (x < y) = c := by
  obtain ⟨_, x', y', _, hy, hargs, _⟩ := spec_wordLt (spec_node hp hM h)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, rfl⟩ := wordValue_inj (ha.symm.trans hargs.1)
  exact ⟨y', hy, hargs.2, less_spec hp hM h ha hargs.2⟩

theorem less_right {lt a b w y : Nat} (h : p.nodes[lt]? = some ⟨.wordLt, [a, b]⟩)
    (hb : p.den M b = wordValue w y) :
    ∃ x, x < 2 ^ w ∧ p.den M a = wordValue w x ∧
      ∀ c, p.den M lt ∈ Dom.bool c ↔ decide (x < y) = c := by
  obtain ⟨_, x', y', hx, _, hargs, _⟩ := spec_wordLt (spec_node hp hM h)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, rfl⟩ := wordValue_inj (hb.symm.trans hargs.2)
  exact ⟨x', hx, hargs.1, less_spec hp hM h hargs.1 hb⟩

/-- Operators that work on each bit alone. -/
theorem bitwise_spec {f : WordBinary} {u w w' a b x : Nat} (hx : p.den M u = wordValue w x)
    (h : p.nodes[u]? = some ⟨.wordBinary f w', [a, b]⟩) :
    ∃ y z, y < 2 ^ w ∧ z < 2 ^ w ∧ p.den M a = wordValue w y ∧ p.den M b = wordValue w z ∧
      x = f.apply w y z % 2 ^ w := by
  obtain ⟨y, z, hy, hz, hargs, h⟩ := spec_wordBinary (spec_node hp hM h)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, rfl⟩ := wordValue_inj (hx.symm.trans h)
  exact ⟨y, z, hy, hz, hargs.1, hargs.2, rfl⟩

omit hp hM in
theorem constantCovers_sound {n w u j c y : Nat} (hn : IsBit (p.den M) n w u j c y) :
    ∀ d ∈ constantCovers w c n j, Holds d (p.den M) := by
  intro d hd
  simp only [constantCovers, List.mem_map, List.mem_filter, Prod.exists] at hd
  obtain ⟨l, h, b, ⟨_, hrun⟩, rfl⟩ := hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, isRun, beq_iff_eq] at hrun
  obtain ⟨hlh, hrun⟩ := hrun
  rw [List.cons_append, holds_cons, hn.mem]
  by_cases h1 : y < l
  · refine .inr ⟨(j, .num (.atMost (l - 1 : Nat))), ?_, ?_⟩
    · simp [show l ≠ 0 by omega]
    · exact (mem_atMost_word hn.hy hn.hj).2 (by omega)
  · by_cases h2 : h ≤ y
    · by_cases h3 : (!b) = true ∧ w ≤ h
      · left
        rw [testBit_high hn.hx (by omega)]
        simpa using h3.1.symm
      · refine .inr ⟨(j, .num (.atLeast h)), ?_, ?_⟩
        · simp only [h3, ite_false, List.mem_append, List.mem_singleton, or_true]
        · exact (mem_atLeast_word hn.hy hn.hj).2 (by omega)
    · left
      have hbit := congrArg (·.testBit (y - l)) hrun
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        show y - l + l = y by omega, show y - l < h - l by omega, decide_true,
        Bool.true_and] at hbit
      rw [hbit]
      cases b
      · simp
      · simp only [ite_true, Nat.testBit_two_pow_sub_one]
        simp; omega

omit hp hM in
/-- The sum of two positions is a position, or there is no bit there. -/
theorem shifted_covers {w x y s d : Nat} (hy : y < 2 ^ w) (hs : s < 2 ^ w) (hx : x < 2 ^ w)
    (hd : d < 2 ^ w) (h : (d : Int) ≡ y + s [ZMOD (2 ^ w : Nat)]) :
    (d < y ∨ x.testBit (y + s) = false ∨ x.testBit d = true) ∧
      (y ≤ d ∨ x.testBit (y + s) = false) ∧
        (d < y ∨ x.testBit (y + s) = true ∨ x.testBit d = false) := by
  by_cases hlt : y + s < 2 ^ w
  · obtain rfl : d = y + s := eq_of_modEq hd hlt (by exact_mod_cast h)
    cases x.testBit (y + s) <;> simp
  · have hw := Nat.lt_two_pow_self (n := w)
    obtain rfl : d = y + s - 2 ^ w := eq_of_modEq hd (by omega) (h.trans (by
      rw [Nat.cast_sub (by omega)]
      exact Int.modEq_iff_dvd.2 ⟨-1, by push_cast; ring⟩))
    rw [testBit_high hx (show w ≤ y + s by omega)]
    simp; omega

theorem bitCovers_sound {n : Nat} {parts : List Nat} :
    ∀ c ∈ bitCovers p p.tables n parts, Holds c (p.den M) := by
  unfold bitCovers Problem.tables
  dsimp only
  split
  · simp
  · next w u j hn =>
    obtain ⟨x, y, hn⟩ := bit_spec hp hM hn
    split
    · next h =>
      obtain rfl := literal_spec hp hM hn.hx hn.hu h
      exact constantCovers_sound hn
    · next h =>
      split
      · next hs =>
        obtain ⟨xa, xb, _, _, ha, hb, rfl⟩ := bitwise_spec hp hM hn.hu h
        have h1 := (bit_spec_of hp hM hs.1 ha hn.hj).mem
        have h2 := (bit_spec_of hp hM hs.2 hb hn.hj).mem
        have hu := Nat.mod_eq_of_lt (Nat.and_lt_two_pow (n := w) xa ‹xb < 2 ^ w›)
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          holds_cons, holds_nil, hn.mem, h1, h2, WordBinary.apply, hu, Nat.testBit_and]
        cases xa.testBit y <;> cases xb.testBit y <;> simp
      · simp
    · next h =>
      split
      · next hs =>
        obtain ⟨xa, xb, _, _, ha, hb, rfl⟩ := bitwise_spec hp hM hn.hu h
        have h1 := (bit_spec_of hp hM hs.1 ha hn.hj).mem
        have h2 := (bit_spec_of hp hM hs.2 hb hn.hj).mem
        have hu := Nat.mod_eq_of_lt (Nat.or_lt_two_pow ‹xa < 2 ^ w› ‹xb < 2 ^ w›)
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          holds_cons, holds_nil, hn.mem, h1, h2, WordBinary.apply, hu, Nat.testBit_or]
        cases xa.testBit y <;> cases xb.testBit y <;> simp
      · simp
    · next h =>
      split
      · next hs =>
        obtain ⟨xa, xb, _, _, ha, hb, rfl⟩ := bitwise_spec hp hM hn.hu h
        have h1 := (bit_spec_of hp hM hs.1 ha hn.hj).mem
        have h2 := (bit_spec_of hp hM hs.2 hb hn.hj).mem
        have hu := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ‹xa < 2 ^ w› ‹xb < 2 ^ w›)
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          holds_cons, holds_nil, hn.mem, h1, h2, WordBinary.apply, hu, Nat.testBit_xor]
        cases xa.testBit y <;> cases xb.testBit y <;> simp
      · simp
    · next h =>
      split
      · next hs =>
        obtain ⟨c, va, vb, hargs, hu⟩ := spec_ite (spec_node hp hM h)
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
        obtain ⟨xa, ya, h1⟩ := bit_spec hp hM hs.1
        obtain ⟨xb, yb, h2⟩ := bit_spec hp hM hs.2
        obtain ⟨_, rfl⟩ := wordValue_inj (h1.hj.symm.trans hn.hj)
        obtain ⟨_, rfl⟩ := wordValue_inj (h2.hj.symm.trans hn.hj)
        rw [← hargs.2.1, ← hargs.2.2, h1.hu, h2.hu, hn.hu] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          holds_cons, holds_nil, hn.mem, h1.mem, h2.mem, hargs.1, Dom.mem_bool]
        cases c
        · obtain ⟨_, rfl⟩ := wordValue_inj hu
          cases x.testBit _ <;> simp
        · obtain ⟨_, rfl⟩ := wordValue_inj hu
          cases x.testBit _ <;> simp
      · simp
    -- `a << o`
    · next h =>
      split
      · next w' a' d hx =>
        split
        · next hs =>
          obtain ⟨rfl, rfl, hd, hlt⟩ := hs
          obtain ⟨xa, xo, _, hxo, ha, ho, rfl⟩ := bitwise_spec hp hM hn.hu h
          obtain ⟨xa', yd, h1⟩ := bit_spec hp hM hx
          obtain ⟨_, rfl⟩ := wordValue_inj (ha.symm.trans h1.hu)
          have hd := equals_spec hp hM h1.hy h1.hj (of_decide_eq_true hd)
          rw [Linear.eval_sub] at hd
          have hd := hd.trans ((sum_spec hp hM hn.hy hn.hj).sub (sum_spec hp hM hxo ho))
          have hlt := less_spec hp hM (eq_of_beq hlt) hn.hj ho
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            holds_cons, holds_nil, hn.mem, h1.mem, hlt, mem_atLeast_word hn.hy hn.hj,
            decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt, WordBinary.apply]
          have hy := hn.hy
          by_cases hle : xo ≤ y
          · obtain rfl : yd = y - xo := eq_of_modEq h1.hy (by omega) (by
              rw [Nat.cast_sub hle]; exact hd)
            by_cases hw : y < w'
            · rw [Nat.testBit_mod_two_pow, ite_eq_left (by omega), Nat.testBit_mul_two_pow]
              simp only [hw, hle, decide_true, Bool.true_and]
              cases xa.testBit (y - xo) <;> simp
            · rw [testBit_high (Nat.mod_lt _ (Nat.two_pow_pos w')) (by omega)]
              simp [hle, show (w' : Int) ≤ y by omega]
          · have hlow : (((if xo < w' then xa * 2 ^ xo else 0) % 2 ^ w').testBit y) = false := by
              rw [Nat.testBit_mod_two_pow]
              split
              · rw [Nat.testBit_mul_two_pow]; simp [hle]
              · simp
            rw [hlow]
            simp [show y < xo by omega]
        · simp
      · simp
    -- `a >> o`
    · next h =>
      split
      · next w' a' d hx =>
        split
        · next hs =>
          obtain ⟨rfl, rfl, hd, hlt⟩ := hs
          obtain ⟨xa, xo, _, hxo, ha, ho, rfl⟩ := bitwise_spec hp hM hn.hu h
          obtain ⟨xa', yd, h1⟩ := bit_spec hp hM hx
          obtain ⟨_, rfl⟩ := wordValue_inj (ha.symm.trans h1.hu)
          have hd := equals_spec hp hM h1.hy h1.hj (of_decide_eq_true hd)
          rw [Linear.eval_add] at hd
          have hd := hd.trans ((sum_spec hp hM hn.hy hn.hj).add (sum_spec hp hM hxo ho))
          have hlt := less_spec hp hM (eq_of_beq hlt) h1.hj hn.hj
          have hbit : (((if xo < w' then xa / 2 ^ xo else 0) % 2 ^ w').testBit y) =
              xa.testBit (y + xo) := by
            rw [Nat.mod_eq_of_lt (by
              split
              · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) h1.hx
              · exact Nat.two_pow_pos _)]
            split
            · rw [Nat.testBit_div_two_pow]
            · rw [Nat.zero_testBit, testBit_high h1.hx (by omega)]
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            holds_cons, holds_nil, hn.mem, h1.mem, hlt, WordBinary.apply, hbit, Bool.not_false,
            decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt]
          exact shifted_covers hn.hy hxo h1.hx h1.hy hd
        · simp
      · simp
    -- `a mod 2 ^ k`
    · next h =>
      split
      · next m k hm hk =>
        split
        · next hs =>
          obtain ⟨rfl, hx, hlt⟩ := hs
          obtain ⟨xa, xm, _, hxm, ha, hm', rfl⟩ := bitwise_spec hp hM hn.hu h
          have h1 := bit_spec_of hp hM hx ha hn.hj
          obtain rfl := literal_spec hp hM hxm hm' hm
          obtain ⟨yk, hyk, hk', hlt⟩ := less_left hp hM (eq_of_beq hlt) hn.hj
          obtain rfl := literal_spec hp hM hyk hk' hk
          have hbit : ((xa % 2 ^ yk % 2 ^ w).testBit y) = (decide (y < yk) && xa.testBit y) := by
            rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) h1.hx), Nat.testBit_mod_two_pow]
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            holds_cons, holds_nil, hn.mem, h1.mem, hlt, WordBinary.apply, hbit]
          cases decide (y < yk) <;> cases xa.testBit y <;> simp
        · simp
      · simp
    -- `a / 2 ^ k`
    · next h =>
      split
      · next m k w' a' d hm hk hx =>
        split
        · next hs =>
          obtain ⟨rfl, rfl, rfl, hd, hlt⟩ := hs
          obtain ⟨xa, xm, _, hxm, ha, hm', rfl⟩ := bitwise_spec hp hM hn.hu h
          obtain ⟨xa', yd, h1⟩ := bit_spec hp hM hx
          obtain ⟨_, rfl⟩ := wordValue_inj (ha.symm.trans h1.hu)
          obtain rfl := literal_spec hp hM hxm hm' hm
          have hkw : k < 2 ^ w' := Nat.lt_trans Nat.lt_two_pow_self hxm
          have hd := equals_spec hp hM h1.hy h1.hj (of_decide_eq_true hd)
          rw [Linear.eval_add, Linear.eval_const] at hd
          have hd := hd.trans ((sum_spec hp hM hn.hy hn.hj).add_right (k : Int))
          have hlt := less_spec hp hM (eq_of_beq hlt) h1.hj hn.hj
          have hpos := Nat.two_pow_pos k
          have hbit : (((if 2 ^ k = 0 then 2 ^ w' - 1 else xa / 2 ^ k) % 2 ^ w').testBit y) =
              xa.testBit (y + k) := by
            rw [ite_eq_right (by omega),
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) h1.hx),
              Nat.testBit_div_two_pow]
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            holds_cons, holds_nil, hn.mem, h1.mem, hlt, WordBinary.apply, hbit, Bool.not_false,
            decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt]
          exact shifted_covers hn.hy hkw h1.hx h1.hy hd
        · simp
      · simp
    -- `-1 - a`
    · split
      · next w' a j' hx =>
        split
        · next hs =>
          obtain ⟨rfl, rfl, hu⟩ := hs
          obtain ⟨xa, ya, h1⟩ := bit_spec hp hM hx
          obtain ⟨_, rfl⟩ := wordValue_inj (h1.hj.symm.trans hn.hj)
          have hu := equals_spec hp hM hn.hx hn.hu (of_decide_eq_true hu)
          rw [Linear.eval_sub, Linear.eval_const] at hu
          have hu := hu.trans ((Int.ModEq.refl (-1)).sub (sum_spec hp hM h1.hx h1.hu))
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            holds_cons, holds_nil, hn.mem, h1.mem, mem_atLeast_word hn.hy hn.hj,
            testBit_inverted hn.hx h1.hx hu]
          by_cases hw : ya < w' <;> cases xa.testBit ya <;> simp [hw]
          omega
        · simp
      · simp
    -- `a * 2 ^ k`
    · split
      · next k w' a d hk hx =>
        split
        · next hs =>
          obtain ⟨hkw, rfl, hu, hd, hlt⟩ := hs
          obtain ⟨xa, yd, h1⟩ := bit_spec hp hM hx
          obtain ⟨yk, hyk, hk', hlt⟩ := less_left hp hM (eq_of_beq hlt) hn.hj
          obtain rfl := literal_spec hp hM hyk hk' hk
          have hu := equals_spec hp hM hn.hx hn.hu (of_decide_eq_true hu)
          rw [Linear.eval_scale] at hu
          have hu := hu.trans ((sum_spec hp hM h1.hx h1.hu).mul_left _)
          have hd := equals_spec hp hM h1.hy h1.hj (of_decide_eq_true hd)
          rw [Linear.eval_sub, Linear.eval_const] at hd
          have hd := hd.trans ((sum_spec hp hM hn.hy hn.hj).sub_right (yk : Int))
          have hy := hn.hy
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            holds_cons, holds_nil, hn.mem, h1.mem, hlt, mem_atLeast_word hn.hy hn.hj,
            testBit_scaled hn.hx hu, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt]
          by_cases hle : yk ≤ y
          · obtain rfl : yd = y - yk := eq_of_modEq h1.hy (by omega) (by
              rw [Nat.cast_sub hle]; exact hd)
            by_cases hw : y < w' <;> cases xa.testBit (y - yk) <;> simp [hle, hw]
            omega
          · simp [hle, show y < yk by omega]
        · simp
      · simp
    -- `a - 1` and `-a`
    · split
      · next w' a j' hx =>
        split
        · next hs =>
          obtain ⟨rfl, rfl, hc, hlt, hgt⟩ := hs
          obtain ⟨xa, ya, h1⟩ := bit_spec hp hM hx
          obtain ⟨_, rfl⟩ := wordValue_inj (h1.hj.symm.trans hn.hj)
          obtain ⟨xa', _, ha, hc⟩ := spec_wordUnary (spec_node hp hM hc)
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
          obtain ⟨_, rfl⟩ := wordValue_inj (h1.hu.symm.trans ha)
          have hle := lowestFrom_le xa w' 0
          rw [WordUnary.apply, Nat.mod_eq_of_lt (by
            have := Nat.lt_two_pow_self (n := w'); omega)] at hc
          have hlt := less_spec hp hM (eq_of_beq hlt) hn.hj hc
          have hgt := less_spec hp hM (eq_of_beq hgt) hc hn.hj
          split
          · next hu =>
            have hu := equals_spec hp hM hn.hx hn.hu (of_decide_eq_true hu)
            rw [Linear.eval_sub, Linear.eval_const] at hu
            have hu := hu.trans ((sum_spec hp hM h1.hx h1.hu).sub_right 1)
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
              holds_cons, holds_nil, hn.mem, h1.mem, hlt, hgt, testBit_pred hn.hx h1.hx hu,
              decide_eq_true_eq, decide_eq_false_iff_not]
            rcases Nat.lt_trichotomy ya (lowestFrom xa 0 w') with h | h | h
            · simp [h, Nat.le_of_lt h]
            · simp [h]
            · simp only [h, Nat.not_lt_of_gt h, Nat.ne_of_gt h]
              cases xa.testBit ya <;> simp
          · split
            · next hu =>
              have hu := equals_spec hp hM hn.hx hn.hu (of_decide_eq_true hu)
              rw [Linear.eval_scale] at hu
              have hu := hu.trans ((sum_spec hp hM h1.hx h1.hu).mul_left _)
              rw [neg_one_mul] at hu
              simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
                holds_cons, holds_nil, hn.mem, h1.mem, hlt, hgt, testBit_negated hn.hx h1.hx hu,
                decide_eq_true_eq, decide_eq_false_iff_not, mem_atLeast_word hn.hy hn.hj]
              have hw : ya < w' ∨ (w' : Int) ≤ ya := by omega
              rcases Nat.lt_trichotomy ya (lowestFrom xa 0 w') with h | h | h
              · simp [h, Nat.le_of_lt h]
              · rcases hw with hw | hw <;> simp [← h, hw]
              · simp only [h, Nat.not_lt_of_gt h, Nat.ne_of_gt h]
                rcases hw with hw | hw <;> cases xa.testBit ya <;> simp [hw]
            · simp
        · simp
      · simp
    · simp

theorem Position.covers_sound (b : Position) :
    ∀ c ∈ b.covers p p.tables, Holds c (p.den M) := by
  cases b with
  | bit n parts => exact bitCovers_sound hp hM
  | below n c lt =>
    simp only [Position.covers]
    split
    · next w u j hn =>
      obtain ⟨x, y, hn⟩ := bit_spec hp hM hn
      split
      · next hs =>
        obtain ⟨hc, hlt⟩ := hs
        obtain ⟨x', _, hu, hc⟩ := spec_wordUnary (spec_node hp hM hc)
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hu
        obtain ⟨_, rfl⟩ := wordValue_inj (hn.hu.symm.trans hu)
        have hle := lowestFrom_le x w 0
        rw [WordUnary.apply, Nat.mod_eq_of_lt (by
          have := Nat.lt_two_pow_self (n := w); omega)] at hc
        have hlt := less_spec hp hM hlt hn.hj hc
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, holds_cons, holds_nil,
          hn.mem, hlt, decide_eq_false_iff_not]
        by_cases h : y < lowestFrom x 0 w
        · exact .inr (testBit_of_lt_lowestFrom x w 0 y (Nat.zero_le _) h)
        · exact .inl h
      · simp
    · simp
  | above n c lt =>
    simp only [Position.covers]
    split
    · next w u j hn =>
      obtain ⟨x, y, hn⟩ := bit_spec hp hM hn
      split
      · next hs =>
        obtain ⟨hc, hlt⟩ := hs
        obtain ⟨x', _, hu, hc⟩ := spec_wordUnary (spec_node hp hM hc)
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hu
        obtain ⟨_, rfl⟩ := wordValue_inj (hn.hu.symm.trans hu)
        rw [WordUnary.apply, Nat.mod_eq_of_lt (log2_lt_two_pow hn.hx)] at hc
        have hlt := less_spec hp hM hlt hc hn.hj
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, holds_cons, holds_nil,
          hn.mem, hlt, decide_eq_false_iff_not]
        by_cases h : x.log2 < y
        · refine .inr ?_
          by_cases h0 : x = 0
          · simp [h0]
          · exact Nat.testBit_lt_two_pow ((Nat.log2_lt h0).1 h)
        · exact .inl h
      · simp
    · simp
  | order lt n m =>
    simp only [Position.covers]
    split
    · next w a c w' b c' hn hm =>
      split
      · next v z hc =>
        split
        · next hs =>
          obtain ⟨rfl, rfl, rfl, hz, hlt⟩ := hs
          obtain ⟨x, y, hn⟩ := bit_spec hp hM hn
          obtain ⟨x', y', hm⟩ := bit_spec hp hM hm
          obtain ⟨_, rfl⟩ := wordValue_inj (hn.hj.symm.trans hm.hj)
          obtain ⟨_, _, _, _, hzlt, hargs, hz⟩ := spec_xor (spec_node hp hM hz)
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
          obtain ⟨_, rfl⟩ := wordValue_inj (hn.hu.symm.trans hargs.1)
          obtain ⟨_, rfl⟩ := wordValue_inj (hm.hu.symm.trans hargs.2)
          obtain ⟨_, _, hu, hc⟩ := spec_wordUnary (spec_node hp hM hc)
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hu
          obtain ⟨_, rfl⟩ := wordValue_inj (hz.symm.trans hu)
          rw [WordUnary.apply, Nat.mod_eq_of_lt (log2_lt_two_pow hzlt)] at hc
          obtain ⟨_, rfl⟩ := wordValue_inj (hn.hj.symm.trans hc)
          have hlt := less_spec hp hM hlt hn.hu hm.hu
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            holds_cons, holds_nil, hn.mem, hm.mem, hlt, mem_point_word hzlt hz,
            decide_eq_true_eq, decide_eq_false_iff_not]
          by_cases h0 : x ^^^ x' = 0
          · obtain rfl := Nat.xor_eq_zero_iff.1 h0
            simp
          · obtain ⟨h1, h2⟩ := lt_iff_testBit h0
            by_cases h : x < x'
            · simp [h, h1.1 h, h2.1 h]
            · have h1 := mt h1.2 h
              have h2 := mt h2.2 h
              simp_all
        · simp
      · simp
    · simp
  | agree n m e =>
    simp only [Position.covers]
    split
    · next w u j w' v k hn hm =>
      split
      · next hs =>
        obtain ⟨rfl, huv, hjk⟩ := hs
        obtain ⟨x, y, hn⟩ := bit_spec hp hM hn
        obtain ⟨x', y', hm⟩ := bit_spec hp hM hm
        have same : ∀ a b : Nat, (a == b || p.nodes[e]? == some ⟨.eq, [a, b]⟩ ||
            p.nodes[e]? == some ⟨.eq, [b, a]⟩) = true →
            p.den M a = p.den M b ∨ p.den M e ∈ Dom.bool false := by
          intro a b h
          rw [Bool.or_eq_true, Bool.or_eq_true] at h
          rcases h with (h | h) | h
          · exact .inl (by rw [eq_of_beq h])
          all_goals
            obtain ⟨u, v, c, hargs, hc, hiff⟩ := spec_eq (spec_node hp hM (eq_of_beq h))
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
            cases c
            · exact .inr (by rw [hc, Dom.mem_bool])
            · exact .inl (by rw [hargs.1, hargs.2, hiff.1 rfl])
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          holds_cons, holds_nil, hn.mem, hm.mem]
        rcases same u v huv with h1 | h1
        · rcases same j k hjk with h2 | h2
          · obtain ⟨_, rfl⟩ := wordValue_inj (hn.hu.symm.trans (h1.trans hm.hu))
            obtain ⟨_, rfl⟩ := wordValue_inj (hn.hj.symm.trans (h2.trans hm.hj))
            cases x.testBit y <;> simp
          · simp [h2]
        · simp [h1]
      · simp
    · simp

end

end Eremos.Cover
