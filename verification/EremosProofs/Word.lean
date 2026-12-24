import Cpc.Proofs.ModelEval
import EremosProofs.Meaning
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Bit-vectors in Logos

Logos represents a bit-vector by its width and a number. These are its operators as
functions on natural numbers, which `Eremos/Word.lean` computes with.
-/

namespace Eremos

open Smtm SmtEval

/-- The bit-vector of Logos with width `w` that stands for `n`. -/
abbrev wordValue (w n : Nat) : SmtValue := .Binary w n

theorem pow2_natCast (w : Nat) : native_int_pow2 (w : Int) = ((2 ^ w : Nat) : Int) := by
  simp [native_int_pow2, native_zexp_total]

/-- What `wordValue` gives after an operator reduces its result. -/
theorem binary_mod {w n : Nat} {x : Int} (h : x % ((2 ^ w : Nat) : Int) = (n % 2 ^ w : Nat)) :
    SmtValue.Binary w (native_mod_total x (native_int_pow2 w)) = wordValue w (n % 2 ^ w) := by
  rw [native_mod_total, pow2_natCast, h]

theorem natCast_mod_eq {w n : Nat} {x : Int} (h : x = n) :
    x % ((2 ^ w : Nat) : Int) = (n % 2 ^ w : Nat) := by
  rw [h]; exact (Int.natCast_mod _ _).symm

theorem ofInt_natCast (w n : Nat) : BitVec.ofInt w (n : Int) = BitVec.ofNat w n := by
  simp

theorem toInt_emod {w : Nat} (x : BitVec w) : x.toInt % ((2 ^ w : Nat) : Int) = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [Int.sub_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-! ## Operators -/

variable {M : SmtModel}

theorem WordBinary.eval_toSmt (f : WordBinary) {w x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    {a b : SmtTerm} (ha : __smtx_model_eval M a = wordValue w x)
    (hb : __smtx_model_eval M b = wordValue w y) :
    __smtx_model_eval M (f.toSmt a b) = wordValue w (f.apply w x y % 2 ^ w) := by
  -- The bitwise operators of Logos go through `BitVec`.
  have hbits : ∀ {g : Int} {h : BitVec w → BitVec w → BitVec w} {k : Nat → Nat → Nat},
      (∀ x y : BitVec w, (h x y).toNat = k x.toNat y.toNat) → k x y < 2 ^ w →
      (w = 0 → g = 0) →
      (w ≠ 0 → g = (h (.ofInt w (x : Int)) (.ofInt w (y : Int))).toInt) →
      g % ((2 ^ w : Nat) : Int) = (k x y % 2 ^ w : Nat) := by
    intro g h k hk hlt h0 h1
    by_cases hw : w = 0
    · subst hw
      simp [h0 rfl]
    · rw [h1 hw, toInt_emod, hk, ofInt_natCast, ofInt_natCast, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hlt]
  cases f <;> simp only [toSmt, __smtx_model_eval, ha, hb, __smtx_model_eval_bvand,
    __smtx_model_eval_bvor, __smtx_model_eval_bvxor, __smtx_model_eval_bvadd,
    __smtx_model_eval_bvmul, __smtx_model_eval_bvudiv, __smtx_model_eval_bvurem,
    __smtx_model_eval_bvshl, __smtx_model_eval_bvlshr] <;> refine binary_mod ?_
  · exact hbits (h := (· &&& ·)) (k := (· &&& ·)) (fun _ _ => BitVec.toNat_and ..) (Nat.lt_of_le_of_lt Nat.and_le_left hx)
      (fun h => by simp [h, native_binary_and, native_ite, native_zeq])
      (fun h => by simp [h, native_binary_and, native_ite, native_zeq, native_piand])
  · exact hbits (h := (· ||| ·)) (k := (· ||| ·)) (fun _ _ => BitVec.toNat_or ..) (Nat.or_lt_two_pow hx hy)
      (fun h => by simp [h, native_binary_or, native_ite, native_zeq])
      (fun h => by simp [h, native_binary_or, native_ite, native_zeq, impl_native_pior])
  · exact hbits (h := (· ^^^ ·)) (k := (· ^^^ ·)) (fun _ _ => BitVec.toNat_xor ..) (Nat.xor_lt_two_pow hx hy)
      (fun h => by simp [h, native_binary_xor, native_ite, native_zeq])
      (fun h => by simp [h, native_binary_xor, native_ite, native_zeq, impl_native_pixor])
  · exact natCast_mod_eq (by simp [native_zplus, apply])
  · exact natCast_mod_eq (by simp [native_zmult, apply])
  · refine natCast_mod_eq ?_
    simp only [native_ite, native_zeq, native_binary_max, native_zplus, native_zneg, pow2_natCast,
      native_div_total, apply]
    have := Nat.two_pow_pos w
    by_cases h : y = 0
    · simp [h]; omega
    · simp [h]
  · refine natCast_mod_eq ?_
    simp only [native_ite, native_zeq, native_mod_total, apply]
    by_cases h : y = 0 <;> simp [h]
  · simp only [native_zmult, pow2_natCast, apply]
    split
    · exact natCast_mod_eq (by simp)
    · next h =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      have : (x : Int) * ((2 ^ (w + k) : Nat) : Int) = ((2 ^ w * (x * 2 ^ k) : Nat) : Int) := by
        push_cast; ring
      rw [this, ← Int.natCast_mod, Nat.mul_mod_right, Nat.zero_mod]
  · simp only [native_div_total, pow2_natCast, apply]
    split
    · exact natCast_mod_eq (by simp)
    · next h =>
      have : x / 2 ^ y = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      exact natCast_mod_eq (by rw [← Int.natCast_div, this])

theorem eval_wordLt {w x y : Nat} {a b : SmtTerm}
    (ha : __smtx_model_eval M a = wordValue w x) (hb : __smtx_model_eval M b = wordValue w y) :
    __smtx_model_eval M (.bvult a b) = .Boolean (decide (x < y)) := by
  simp [__smtx_model_eval, ha, hb, __smtx_model_eval_bvult, __smtx_model_eval_bvugt, native_zlt]

theorem eval_concat {u w x y : Nat} {a b : SmtTerm}
    (ha : __smtx_model_eval M a = wordValue u x) (hb : __smtx_model_eval M b = wordValue w y) :
    __smtx_model_eval M (.concat a b) =
      wordValue (u + w) ((x * 2 ^ w + y) % 2 ^ (u + w)) := by
  simp only [__smtx_model_eval, ha, hb, __smtx_model_eval_concat, native_zplus, ← Nat.cast_add]
  exact binary_mod (natCast_mod_eq (by simp [native_binary_concat, native_zplus, native_zmult,
    pow2_natCast]))

theorem eval_extract {w x h l : Nat} (hl : l ≤ h) {a : SmtTerm}
    (ha : __smtx_model_eval M a = wordValue w x) :
    __smtx_model_eval M (.extract (.Numeral h) (.Numeral l) a) =
      wordValue (h + 1 - l) (x / 2 ^ l % 2 ^ (h + 1 - l)) := by
  have : (h : Int) + 1 + -(l : Int) = ((h + 1 - l : Nat) : Int) := by omega
  simp only [__smtx_model_eval, ha, __smtx_model_eval_extract, native_zplus, native_zneg, this]
  exact binary_mod (natCast_mod_eq (by simp [native_binary_extract, native_div_total,
    pow2_natCast]))

theorem eval_zeroExtend {w x k : Nat} (hx : x < 2 ^ w) {a : SmtTerm}
    (ha : __smtx_model_eval M a = wordValue w x) :
    __smtx_model_eval M (.zero_extend (.Numeral k) a) = wordValue (k + w) (x % 2 ^ (k + w)) := by
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
  simp [__smtx_model_eval, ha, __smtx_model_eval_zero_extend, native_zplus]

theorem eval_signExtend {w x k : Nat} (hx : x < 2 ^ w) {a : SmtTerm}
    (ha : __smtx_model_eval M a = wordValue w x) :
    __smtx_model_eval M (.sign_extend (.Numeral k) a) =
      wordValue (k + w) (signExtend w k x % 2 ^ (k + w)) := by
  simp only [__smtx_model_eval, ha, __smtx_model_eval_sign_extend, native_zplus, ← Nat.cast_add]
  refine binary_mod ?_
  have hle : 2 ^ w ≤ 2 ^ (k + w) := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [native_binary_uts, native_zplus, native_zmult, native_zneg, native_mod_total,
    signExtend]
  cases w with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    simp [native_int_pow2, native_zexp_total]
  | succ v =>
    rw [show ((v + 1 : Nat) : Int) + -1 = (v : Int) by omega, pow2_natCast, ← Int.natCast_mod,
      Nat.add_sub_cancel]
    rw [Nat.pow_succ] at hx
    split
    · next h => exact natCast_mod_eq (by rw [Nat.mod_eq_of_lt h]; omega)
    · next h =>
      have hmod : x % 2 ^ v = x - 2 ^ v := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hpow : 2 ^ (v + 1) = 2 ^ v * 2 := Nat.pow_succ ..
      have heq : ((x + (2 ^ (k + (v + 1)) - 2 ^ (v + 1)) : Nat) : Int) =
          2 * ((x - 2 ^ v : Nat) : Int) + -(x : Int) + ((2 ^ (k + (v + 1)) : Nat) : Int) := by
        omega
      rw [hmod, Int.natCast_mod, heq, Int.add_emod_right]

theorem eval_wordToInt {w x : Nat} {a : SmtTerm} (ha : __smtx_model_eval M a = wordValue w x) :
    __smtx_model_eval M (.ubv_to_int a) = .Numeral x := by
  simp [__smtx_model_eval, ha, __smtx_model_eval_ubv_to_int]

theorem eval_intToWord {w : Nat} {n : Int} {a : SmtTerm}
    (ha : __smtx_model_eval M a = .Numeral n) :
    __smtx_model_eval M (.int_to_bv (.Numeral w) a) =
      wordValue w (n % (2 ^ w : Nat)).toNat := by
  have := Int.emod_nonneg n (b := (2 ^ w : Nat)) (by have := Nat.two_pow_pos w; omega)
  simp only [__smtx_model_eval, ha, __smtx_model_eval_int_to_bv, native_mod_total, pow2_natCast,
    wordValue, SmtValue.Binary.injEq, true_and]
  exact (Int.toNat_of_nonneg this).symm

/-! ## Operators on one bit-vector -/

theorem eval_bitTerm {w x : Nat} {a : SmtTerm} (ha : __smtx_model_eval M a = wordValue w x)
    (k : Nat) : __smtx_model_eval M (bitTerm a k) = .Boolean (x.testBit k) := by
  have h := eval_extract (M := M) (Nat.le_refl k) ha
  rw [show k + 1 - k = 1 by omega, Nat.pow_one] at h
  simp only [bitTerm, __smtx_model_eval] at h ⊢
  rw [h, Nat.testBit_eq_decide_div_mod_eq]
  simp only [__smtx_model_eval_eq, native_veq, wordValue, SmtValue.Binary.injEq, Nat.cast_one,
    true_and, SmtValue.Boolean.injEq, decide_eq_decide]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

theorem eval_lowestTerm {w x : Nat} {a : SmtTerm} (ha : __smtx_model_eval M a = wordValue w x) :
    ∀ n k, __smtx_model_eval M (lowestTerm w a k n) = wordValue w (lowestFrom x k n)
  | 0, k => by simp [lowestTerm, lowestFrom, __smtx_model_eval]
  | n + 1, k => by
    rw [lowestTerm, lowestFrom]
    simp only [__smtx_model_eval, eval_bitTerm ha, eval_lowestTerm ha n]
    cases x.testBit k <;> simp [__smtx_model_eval_ite]

theorem eval_highestTerm {w x : Nat} {a : SmtTerm} (ha : __smtx_model_eval M a = wordValue w x) :
    ∀ n, __smtx_model_eval M (highestTerm w a n) = wordValue w (x % 2 ^ n).log2
  | 0 => by simp [highestTerm, __smtx_model_eval, Nat.mod_one]
  | n + 1 => by
    rw [highestTerm]
    simp only [__smtx_model_eval, eval_bitTerm ha, eval_highestTerm ha n]
    have hlt : x % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have hbit := Nat.testBit_eq_decide_div_mod_eq (x := x) (i := n)
    have hpos := Nat.two_pow_pos n
    rw [Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with h | h
    · simp [__smtx_model_eval_ite, hbit, h]
    · have : (x % 2 ^ n + 2 ^ n).log2 = n :=
        (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by rw [Nat.pow_succ]; omega⟩
      simp [__smtx_model_eval_ite, hbit, h, this]

theorem lowestFrom_le (x : Nat) : ∀ n k, lowestFrom x k n ≤ k + n
  | 0, k => by simp [lowestFrom]
  | n + 1, k => by
    rw [lowestFrom]
    have := lowestFrom_le x n (k + 1)
    split <;> omega

theorem testBit_lowestFrom (x : Nat) :
    ∀ n k, lowestFrom x k n < k + n → x.testBit (lowestFrom x k n) = true
  | 0, k => by simp [lowestFrom]
  | n + 1, k => by
    rw [lowestFrom]
    split
    · next h => exact fun _ => h
    · exact fun h => testBit_lowestFrom x n (k + 1) (by omega)

theorem testBit_of_lt_lowestFrom (x : Nat) :
    ∀ n k j, k ≤ j → j < lowestFrom x k n → x.testBit j = false
  | 0, k, j => by rw [lowestFrom]; omega
  | n + 1, k, j => by
    rw [lowestFrom]
    split
    · omega
    · next h =>
      intro hk hj
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · simpa using h
      · exact testBit_of_lt_lowestFrom x n (k + 1) j hk hj

/-- A number that is not zero has a lowest one. -/
theorem lowestFrom_lt {w x : Nat} (hx : x < 2 ^ w) (h0 : x ≠ 0) : lowestFrom x 0 w < w := by
  by_contra h
  have := lowestFrom_le x w 0
  refine h0 (Nat.eq_of_testBit_eq fun j => ?_)
  rw [Nat.zero_testBit]
  by_cases hj : j < w
  · exact testBit_of_lt_lowestFrom x w 0 j (Nat.zero_le _) (by omega)
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

theorem log2_lt_two_pow {w x : Nat} (hx : x < 2 ^ w) : x.log2 < 2 ^ w := by
  by_cases h : x = 0
  · simp [h]
  · exact Nat.lt_of_lt_of_le ((Nat.log2_lt h).2 hx) Nat.lt_two_pow_self.le

theorem WordUnary.eval_toSmt (f : WordUnary) {w x : Nat} (hx : x < 2 ^ w) {a : SmtTerm}
    (ha : __smtx_model_eval M a = wordValue w x) :
    __smtx_model_eval M (f.toSmt w a) = wordValue w (f.apply w x % 2 ^ w) := by
  cases f
  case lowest =>
    have := lowestFrom_le x w 0
    have := Nat.lt_two_pow_self (n := w)
    rw [toSmt, eval_lowestTerm ha, apply, Nat.mod_eq_of_lt (by omega)]
  case highest =>
    rw [toSmt, eval_highestTerm ha, apply, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (log2_lt_two_pow hx)]
  all_goals simp only [toSmt, __smtx_model_eval, ha, __smtx_model_eval_bvnot,
    __smtx_model_eval_bvneg]; refine binary_mod ?_
  · refine natCast_mod_eq ?_
    simp only [native_binary_not, native_zplus, native_zneg, pow2_natCast, apply]
    omega
  · simp only [native_zneg, apply]
    rw [Int.natCast_mod, Nat.cast_sub hx.le, Int.sub_emod_left]

/-- The value only depends on that of the argument. -/
theorem WordUnary.eval_congr (f : WordUnary) {w : Nat} {N : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M a = __smtx_model_eval N b) :
    __smtx_model_eval M (f.toSmt w a) = __smtx_model_eval N (f.toSmt w b) := by
  have hbit : ∀ k, __smtx_model_eval M (bitTerm a k) = __smtx_model_eval N (bitTerm b k) := by
    intro k
    simp only [bitTerm, __smtx_model_eval, h]
  have hlow : ∀ n k, __smtx_model_eval M (lowestTerm w a k n) =
      __smtx_model_eval N (lowestTerm w b k n) := by
    intro n
    induction n with
    | zero => intro k; simp only [lowestTerm, __smtx_model_eval]
    | succ n ih => intro k; simp only [lowestTerm, __smtx_model_eval, hbit, ih]
  have hhigh : ∀ n, __smtx_model_eval M (highestTerm w a n) =
      __smtx_model_eval N (highestTerm w b n) := by
    intro n
    induction n with
    | zero => simp only [highestTerm, __smtx_model_eval]
    | succ n ih => simp only [highestTerm, __smtx_model_eval, hbit, ih]
  cases f
  case lowest => exact hlow _ _
  case highest => exact hhigh _
  all_goals simp only [toSmt, __smtx_model_eval, h]

end Eremos
