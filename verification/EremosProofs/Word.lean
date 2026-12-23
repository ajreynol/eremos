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

theorem WordUnary.eval_toSmt (f : WordUnary) {w x : Nat} (hx : x < 2 ^ w) {a : SmtTerm}
    (ha : __smtx_model_eval M a = wordValue w x) :
    __smtx_model_eval M (f.toSmt a) = wordValue w (f.apply w x % 2 ^ w) := by
  cases f <;> simp only [toSmt, __smtx_model_eval, ha, __smtx_model_eval_bvnot,
    __smtx_model_eval_bvneg] <;> refine binary_mod ?_
  · refine natCast_mod_eq ?_
    simp only [native_binary_not, native_zplus, native_zneg, pow2_natCast, apply]
    omega
  · simp only [native_zneg, apply]
    rw [Int.natCast_mod, Nat.cast_sub hx.le, Int.sub_emod_left]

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

end Eremos
