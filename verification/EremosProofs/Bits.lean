import Eremos.Bits
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Known bits are sound

`b.Has n` says that the number `n` has the bits that `b` says it has. Each operation on
known bits gives bits that the result has.
-/

namespace Eremos.Bits

/-- The number has the bits that are known. -/
def Has (b : Bits) (n : Nat) : Prop :=
  ∀ k, (b.ones.testBit k = true → n.testBit k = true) ∧
    (b.zeros.testBit k = true → n.testBit k = false)

@[simp] theorem testBit_diff (x y k : Nat) :
    (diff x y).testBit k = (x.testBit k && !y.testBit k) := by
  simp only [diff, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit k <;> cases y.testBit k <;> rfl

@[simp] theorem testBit_mask (w k : Nat) : (mask w).testBit k = decide (k < w) :=
  Nat.testBit_two_pow_sub_one w k

theorem has_default (n : Nat) : Has {} n := fun k => by simp

theorem has_exact (w n : Nat) : (exact w n).Has n := fun k => by
  simp only [exact, Nat.testBit_mod_two_pow, testBit_diff, testBit_mask]
  cases n.testBit k <;> simp

variable {a b : Bits} {m n w : Nat}

theorem has_meet (ha : a.Has n) (hb : b.Has n) : (a.meet b).Has n := fun k => by
  have := ha k; have := hb k
  simp only [meet, Nat.testBit_or, Bool.or_eq_true]; tauto

theorem has_join (h : a.Has n ∨ b.Has n) : (a.join b).Has n := fun k => by
  simp only [join, Nat.testBit_and, Bool.and_eq_true]
  rcases h with h | h <;> have := h k <;> tauto

theorem not_has_of_isEmpty (h : a.isEmpty = true) : ¬ a.Has n := by
  intro hn
  simp only [isEmpty, bne_iff_ne, ne_eq] at h
  refine h (Nat.eq_of_testBit_eq fun k => ?_)
  have := hn k
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases h1 : a.ones.testBit k <;> cases h0 : a.zeros.testBit k <;> simp_all

theorem has_low (ha : a.Has n) : (a.low w).Has n := fun k => by
  have := ha k
  simp only [low, Nat.testBit_mod_two_pow, Bool.and_eq_true]; tauto

/-- A number that agrees on the lowest `w` bits. -/
theorem has_low_of_mod (ha : a.Has n) (h : m % 2 ^ w = n % 2 ^ w) : (a.low w).Has m := fun k => by
  have := ha k
  have hk := congrArg (·.testBit k) h
  simp only [Nat.testBit_mod_two_pow] at hk
  simp only [low, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨hw, h⟩ <;> simp only [hw, decide_true, Bool.true_and] at hk <;>
    rw [hk] <;> tauto

theorem low_exact (w n : Nat) : (exact w n).low w = exact w n := by
  have : diff (mask w) n % 2 ^ w = diff (mask w) n := Nat.eq_of_testBit_eq fun k => by
    simp only [Nat.testBit_mod_two_pow, testBit_diff, testBit_mask]
    cases decide (k < w) <;> simp
  simp only [low, exact, Nat.mod_mod, this]

theorem has_flip (hn : n < 2 ^ w) (ha : a.Has n) : (a.flip w).Has (2 ^ w - 1 - n) := fun k => by
  have := ha k
  rw [Nat.sub_sub, Nat.add_comm 1 n, Nat.testBit_two_pow_sub_succ hn]
  simp only [flip, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨hw, h⟩ <;> simp [hw] <;> tauto

theorem has_and (ha : a.Has m) (hb : b.Has n) : (a.and b).Has (m &&& n) := fun k => by
  have := ha k; have := hb k
  simp only [Bits.and, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.and_eq_false_iff]
  tauto

theorem has_or (ha : a.Has m) (hb : b.Has n) : (a.or b).Has (m ||| n) := fun k => by
  have := ha k; have := hb k
  simp only [Bits.or, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.or_eq_false_iff]
  tauto

theorem has_xor (ha : a.Has m) (hb : b.Has n) : (a.xor b).Has (m ^^^ n) := fun k => by
  have := ha k; have := hb k
  simp only [Bits.xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Bool.and_eq_true,
    Bool.or_eq_true]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all

theorem has_andInv (ha : a.Has (m &&& n)) (hb : b.Has n) : (a.andInv b).Has m := fun k => by
  have := hb k
  simp only [andInv, Nat.testBit_and, Bool.and_eq_true]
  have h1 := ha k
  rw [Nat.testBit_and] at h1
  constructor
  · intro h; have := h1.1 h; simp_all
  · rintro ⟨h, h'⟩; have := h1.2 h; simp_all

theorem has_orInv (ha : a.Has (m ||| n)) (hb : b.Has n) : (a.orInv b).Has m := fun k => by
  have := hb k
  have h1 := ha k
  rw [Nat.testBit_or] at h1
  simp only [orInv, Nat.testBit_and, Bool.and_eq_true]
  constructor
  · rintro ⟨h, h'⟩; have := h1.1 h; simp_all
  · intro h; have := h1.2 h; simp_all

theorem has_shiftDown (k : Nat) (ha : a.Has n) : (a.shiftDown k).Has (n / 2 ^ k) := fun i => by
  have := ha (k + i)
  simpa [shiftDown, Nat.testBit_shiftRight, Nat.testBit_div_two_pow, Nat.add_comm] using this

theorem has_shiftUp (k : Nat) (ha : a.Has n) (h : m / 2 ^ k = n) : (a.shiftUp k).Has m := fun i => by
  simp only [shiftUp, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  have hbit : k ≤ i → m.testBit i = n.testBit (i - k) := by
    intro hi
    rw [← h, Nat.testBit_div_two_pow, Nat.sub_add_cancel hi]
  have := ha (i - k)
  constructor <;> rintro ⟨hi, h⟩ <;> rw [hbit hi] <;> tauto

/-! ## Order -/

theorem ones_le (ha : a.Has n) : a.ones ≤ n := by
  have : a.ones &&& n = a.ones := Nat.eq_of_testBit_eq fun k => by
    have := ha k
    rw [Nat.testBit_and]
    cases h : a.ones.testBit k <;> simp_all
  rw [← this]
  exact Nat.and_le_right

theorem le_of_zeros (ha : a.Has n) (hn : n < 2 ^ w) : n ≤ a.greatest w := by
  unfold greatest
  have : n &&& diff (mask w) a.zeros = n := Nat.eq_of_testBit_eq fun k => by
    have := ha k
    rw [Nat.testBit_and, testBit_diff, testBit_mask]
    cases h : n.testBit k
    · rfl
    · have hk : k < w := by
        by_contra hk
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega)
          (Nat.le_of_not_lt hk)))] at h
        cases h
      cases h0 : a.zeros.testBit k <;> simp_all
  rw [← this]
  exact Nat.and_le_right

theorem has_ones {x : Nat} : Has ⟨2 ^ x, 0⟩ n ↔ n.testBit x = true := by
  constructor
  · intro h; exact (h x).1 (by simp)
  · intro h k
    simp only [Nat.testBit_two_pow, decide_eq_true_eq, Nat.zero_testBit]
    exact ⟨fun hk => hk ▸ h, by simp⟩

theorem has_zeros {x : Nat} : Has ⟨0, 2 ^ x⟩ n ↔ n.testBit x = false := by
  constructor
  · intro h; exact (h x).2 (by simp)
  · intro h k
    simp only [Nat.testBit_two_pow, decide_eq_true_eq, Nat.zero_testBit]
    exact ⟨by simp, fun hk => hk ▸ h⟩

theorem has_between {lo hi : Nat} (hn : n < 2 ^ w) (hlo : lo ≤ n) (hhi : n ≤ hi) (fuel : Nat) :
    ∀ {a : Bits}, a.Has n → (a.between w lo hi fuel).Has n := by
  induction fuel with
  | zero => exact fun h => h
  | succ fuel ih =>
    intro a ha
    unfold between
    dsimp only [pow2]
    split
    · exact ha
    · generalize (diff (mask w) (a.ones ||| a.zeros)).log2 = k
      split
      · next h =>
        refine ih (has_meet ha (has_zeros.2 ?_))
        by_contra hk
        have := ones_le (has_meet ha (has_ones.2 (by simpa using hk)))
        omega
      · split
        · next h =>
          refine ih (has_meet ha (has_ones.2 ?_))
          by_contra hk
          have := le_of_zeros (has_meet ha (has_zeros.2 (by simpa using hk))) hn
          omega
        · exact ha

/-! ## Addition -/

/-- The carry into bit `k` of a sum. -/
theorem testBit_carry (x y : Nat) (c : Bool) (k : Nat) :
    ((x + y + c.toNat) ^^^ x ^^^ y).testBit k =
      decide (2 ^ k ≤ x % 2 ^ k + y % 2 ^ k + c.toNat) := by
  have h := BitVec.getLsbD_add_add_bool (i := k) (w := k + 1) (by omega) (.ofNat _ x) (.ofNat _ y) c
  have hsum : (BitVec.ofNat (k + 1) x + BitVec.ofNat (k + 1) y +
      BitVec.setWidth (k + 1) (BitVec.ofBool c)).getLsbD k = (x + y + c.toNat).testBit k := by
    have : BitVec.setWidth (k + 1) (BitVec.ofBool c) = BitVec.ofNat (k + 1) c.toNat := by
      cases c <;> simp
    rw [this, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.getLsbD_ofNat]
    simp
  have hmod : ∀ z : Nat, z % 2 ^ (k + 1) % 2 ^ k = z % 2 ^ k := fun z =>
    Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 (by omega))
  rw [hsum] at h
  simp only [BitVec.getLsbD_ofNat, BitVec.carry, BitVec.toNat_ofNat, hmod,
    show k < k + 1 by omega, decide_true, Bool.true_and, ge_iff_le] at h
  rw [Nat.testBit_xor, Nat.testBit_xor, h]
  cases x.testBit k <;> cases y.testBit k <;> simp

theorem mod_le_mod_of_bits {x y : Nat} (h : ∀ k, x.testBit k = true → y.testBit k = true) (k : Nat) :
    x % 2 ^ k ≤ y % 2 ^ k := by
  have : x % 2 ^ k &&& y % 2 ^ k = x % 2 ^ k := Nat.eq_of_testBit_eq fun i => by
    have := h i
    simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
    cases hx : x.testBit i <;> simp_all
  rw [← this]
  exact Nat.and_le_right

theorem has_add (ha : a.Has m) (hb : b.Has n) (hm : m < 2 ^ w) (hn : n < 2 ^ w) (c : Bool) :
    (a.add w b c).Has ((m + n + c.toNat) % 2 ^ w) := by
  have hlow : ∀ {d : Bits} {l : Nat}, d.Has l → ∀ k, (d.ones % 2 ^ w).testBit k = true →
      l.testBit k = true := by
    intro d l hd k h
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at h
    exact (hd k).1 h.2
  have hhigh : ∀ {d : Bits} {l : Nat}, d.Has l → l < 2 ^ w → ∀ k, l.testBit k = true →
      (diff (mask w) d.zeros).testBit k = true := by
    intro d l hd hl k h
    rw [testBit_diff, testBit_mask]
    have hk : k < w := by
      by_contra hk
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by omega)
        (Nat.le_of_not_lt hk)))] at h
      cases h
    have := hd k
    cases h0 : d.zeros.testBit k <;> simp_all
  -- The carries of `m + n + c` are among those of the greatest sum, and include those of
  -- the least one.
  let least := (a.ones % 2 ^ w + b.ones % 2 ^ w + c.toNat) ^^^ (a.ones % 2 ^ w) ^^^ (b.ones % 2 ^ w)
  let greatest := (diff (mask w) a.zeros + diff (mask w) b.zeros + c.toNat) ^^^
    diff (mask w) a.zeros ^^^ diff (mask w) b.zeros
  have hcarry : Has ⟨least, diff (mask w) greatest⟩ ((m + n + c.toNat) ^^^ m ^^^ n) := fun k => by
    have h1 := mod_le_mod_of_bits (hlow ha) k
    have h2 := mod_le_mod_of_bits (hlow hb) k
    have h3 := mod_le_mod_of_bits (hhigh ha hm) k
    have h4 := mod_le_mod_of_bits (hhigh hb hn) k
    simp only [least, greatest, testBit_diff, testBit_carry, testBit_mask, decide_eq_true_eq,
      decide_eq_false_iff_not, Bool.and_eq_true, Bool.not_eq_true']
    omega
  have hsum : (m ^^^ n) ^^^ ((m + n + c.toNat) ^^^ m ^^^ n) = m + n + c.toNat := by
    refine Nat.eq_of_testBit_eq fun k => ?_
    simp only [Nat.testBit_xor]
    cases m.testBit k <;> cases n.testBit k <;> simp
  have := has_xor (has_xor ha hb) hcarry
  rw [hsum] at this
  exact has_low_of_mod this (Nat.mod_mod _ _)

/-! ## The lowest bits -/

theorem mod_known (ha : a.Has n) : n % 2 ^ a.known = a.ones % 2 ^ a.known := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_mod_two_pow]
  by_cases hi : i < a.known
  · have hbits : (a.ones ||| a.zeros).testBit i = true := by
      unfold known at hi
      dsimp only at hi
      split at hi
      · next h =>
        have := congrArg (·.testBit i) h
        simpa only [Nat.testBit_mod_two_pow, testBit_mask, hi, decide_true, Bool.true_and] using this
      · omega
    have := ha i
    rw [Nat.testBit_or] at hbits
    cases h1 : a.ones.testBit i <;> cases h0 : a.zeros.testBit i <;> simp_all
  · simp [hi]

theorem trailing_le (k x : Nat) : trailing k x ≤ k := by
  unfold trailing
  dsimp only
  split <;> split <;> omega

theorem trailing_dvd (k x : Nat) : 2 ^ trailing k x ∣ x := by
  unfold trailing
  dsimp only
  generalize (if x = 0 then k else min k (lowestOne x)) = t
  split
  · next h => exact Nat.dvd_of_mod_eq_zero h
  · simp

theorem has_mul (ha : a.Has m) (hb : b.Has n) : (a.mul w b).Has (m * n % 2 ^ w) := by
  unfold mul
  have hx := mod_known ha
  have hy := mod_known hb
  generalize a.known = i at hx ⊢
  generalize b.known = j at hy ⊢
  dsimp only
  generalize a.ones % 2 ^ i = x at hx ⊢
  generalize b.ones % 2 ^ j = y at hy ⊢
  have htx := trailing_dvd i x; have hlx := trailing_le i x
  have hty := trailing_dvd j y; have hly := trailing_le j y
  generalize trailing i x = s at htx hlx ⊢
  generalize trailing j y = t at hty hly ⊢
  generalize hk : min w (min (i + t) (j + s)) = k
  -- `m = 2 ^ i * m' + x` and `n = 2 ^ j * n' + y`.
  have hm := Nat.div_add_mod m (2 ^ i)
  have hn := Nat.div_add_mod n (2 ^ j)
  rw [hx] at hm; rw [hy] at hn
  obtain ⟨x', rfl⟩ := htx
  obtain ⟨y', rfl⟩ := hty
  have hdvd : ∀ {u v : Nat}, k ≤ u → 2 ^ k ∣ 2 ^ u * v := fun h =>
    Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 h) _
  have heq : m * n % 2 ^ w % 2 ^ k = 2 ^ s * x' * (2 ^ t * y') % 2 ^ k := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlx
    rw [← hm, ← hn]
    have : (2 ^ (s + d) * (m / 2 ^ (s + d)) + 2 ^ s * x') * (2 ^ j * (n / 2 ^ j) + 2 ^ t * y') =
        2 ^ s * x' * (2 ^ t * y') + (2 ^ (s + d + t) * (m / 2 ^ (s + d) * y') +
          2 ^ (j + s) * ((2 ^ d * (m / 2 ^ (s + d)) + x') * (n / 2 ^ j))) := by
      ring
    rw [this]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_add (hdvd (by omega)) (hdvd (by omega))),
      Nat.add_zero, Nat.mod_mod]
  intro b
  have := has_exact k (2 ^ s * x' * (2 ^ t * y')) b
  have hbit := congrArg (·.testBit b) heq
  simp only [Nat.testBit_mod_two_pow] at hbit
  simp only [exact, Nat.testBit_mod_two_pow, testBit_diff, testBit_mask, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at this ⊢
  constructor <;> rintro ⟨h1, h2⟩ <;> simp only [h1, decide_true, Bool.true_and] at hbit <;>
    simp_all

end Eremos.Bits
