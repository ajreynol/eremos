import Eremos.WordRules
import EremosProofs.Dom

/-!
# The rules for bit-vectors are sound

`f` gives the numbers that the terms stand for. For each operator, the node stands for
what `Eremos/Word.lean` computes, and every fact that the rule gives allows its number.
-/

namespace Eremos

open Itv

theorem forall_mem_given {α : Type u} {c : Bool} {l : List α} {P : α → Prop} :
    (∀ z ∈ given c l, P z) ↔ (c = true → ∀ z ∈ l, P z) := by
  cases c <;> simp [given]

theorem two_pow_pos' (w : Nat) : (0 : Int) < ((2 ^ w : Nat) : Int) := by
  exact_mod_cast Nat.two_pow_pos w

namespace Dom

theorem allows_natCast {I : Itv} {b : Bits} {n : Nat} :
    (num I b).Allows n ↔ (n : Int) ∈ I ∧ b.Has n := by
  simp [allows_num]

theorem Allows.bits' {d : Dom} {n : Nat} (h : d.Allows n) : d.bits.Has n := by
  simpa using h.bits

variable {d e : Dom} {w x y k : Nat}

theorem eq_of_point? {n m : Int} (h : d.Allows n) (hp : d.point? = some m) : n = m := by
  cases d with
  | num => exact Itv.eq_of_point? h.1 hp
  | _ => simp [point?] at hp

theorem allows_invert (h : d.Allows x) (hx : x < 2 ^ w) : (d.invert w).Allows (2 ^ w - 1 - x : Nat) := by
  refine allows_natCast.2 ⟨?_, Bits.has_flip hx h.bits'⟩
  have : ((2 ^ w - 1 - x : Nat) : Int) = (2 ^ w - 1 : Nat) - (x : Int) := by omega
  rw [this]
  exact mem_sub (mem_point.2 rfl) h.itv

theorem allows_negate (h : d.Allows x) (hx : x < 2 ^ w) :
    (d.negate w).Allows ((2 ^ w - x) % 2 ^ w : Nat) := by
  refine allows_natCast.2 ⟨?_, ?_⟩
  · have := mem_wrap (two_pow_pos' w) (mem_neg h.itv)
    rwa [show (-(x : Int)) % ((2 ^ w : Nat) : Int) = ((2 ^ w - x) % 2 ^ w : Nat) by
      rw [Int.natCast_mod, Nat.cast_sub hx.le, Int.sub_emod_left]] at this
  · have := Bits.has_add (Bits.has_flip hx h.bits') (Bits.has_exact w 0)
      (by have := Nat.two_pow_pos w; omega) (Nat.two_pow_pos w) true
    rwa [show 2 ^ w - 1 - x + 0 + true.toNat = 2 ^ w - x by simp; omega] at this

theorem allows_minus (h : d.Allows x) (h' : e.Allows y) (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    {z : Nat} (hz : z < 2 ^ w) (he : x = (z + y) % 2 ^ w) : (d.minus w e).Allows z := by
  have hsum : (x + (2 ^ w - 1 - y) + true.toNat) % 2 ^ w = z := by
    simp only [Bool.toNat_true]
    rw [show x + (2 ^ w - 1 - y) + 1 = x + (2 ^ w - y) by omega, he, Nat.mod_add_mod,
      show z + y + (2 ^ w - y) = z + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
  refine allows_natCast.2 ⟨?_, ?_⟩
  · have := mem_wrap (two_pow_pos' w) (mem_sub h.itv h'.itv)
    rwa [show ((x : Int) - y) % ((2 ^ w : Nat) : Int) = z by
      rw [he, Int.natCast_mod, Int.emod_sub_emod, Nat.cast_add, Int.add_sub_cancel]
      exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hz)] at this
  · have := Bits.has_add h.bits' (Bits.has_flip hy h'.bits') hx
      (by have := Nat.two_pow_pos w; omega) true
    rwa [hsum] at this

theorem allows_shiftDown (h : d.Allows x) (k : Nat) : (d.shiftDown k).Allows (x / 2 ^ k : Nat) := by
  refine allows_natCast.2 ⟨?_, Bits.has_shiftDown k h.bits'⟩
  rw [Int.natCast_div]
  exact mem_div (two_pow_pos' k).ne' h.itv

theorem allows_unshiftDown (h : d.Allows (x / 2 ^ k : Nat)) : (d.unshiftDown k).Allows x := by
  refine allows_natCast.2 ⟨?_, Bits.has_shiftUp k h.bits' rfl⟩
  have hmem : ((x % 2 ^ k : Nat) : Int) ∈ (⟨some 0, some (2 ^ k - 1 : Nat)⟩ : Itv) := by
    have := Nat.mod_lt x (Nat.two_pow_pos k)
    simp only [mem_mk, Option.some.injEq, forall_eq']
    omega
  have := mem_add (mem_scale (k := (2 ^ k : Nat)) h.itv) hmem
  rwa [show ((2 ^ k : Nat) : Int) * (x / 2 ^ k : Nat) + (x % 2 ^ k : Nat) = x by
    exact_mod_cast Nat.div_add_mod x (2 ^ k)] at this

theorem allows_narrow (h : d.Allows x) (w : Nat) : (d.narrow w).Allows x :=
  allows_natCast.2 ⟨h.itv, Bits.has_low h.bits'⟩

theorem allows_lowBits (h : d.Allows x) (k : Nat) : (d.lowBits k).Allows (x % 2 ^ k : Nat) := by
  refine allows_natCast.2 ⟨?_, Bits.has_low_of_mod h.bits' (Nat.mod_mod _ _)⟩
  rw [Int.natCast_mod]
  exact mem_wrap (two_pow_pos' k) h.itv

theorem allows_bits {b : Bits} (h : b.Has x) : (num .top b).Allows x :=
  allows_natCast.2 ⟨mem_top _, h⟩

theorem allows_itv' {I : Itv} (h : (x : Int) ∈ I) : (num I).Allows x := allows_itv.2 h

end Dom

theorem exponent?_eq {n : Int} {k : Nat} (h : exponent? n = some k) : n = (2 ^ k : Nat) := by
  unfold exponent? at h
  dsimp only at h
  split at h
  · next h' => cases h; exact h'
  · simp at h

theorem quotient?_eq {I J : Itv} {x y : Nat} {q : Int} (hx : (x : Int) ∈ I) (hy : (y : Int) ∈ J)
    (h : quotient? I J = some q) : ((x / y : Nat) : Int) = q := by
  unfold quotient? at h
  split at h
  · next a b c d =>
    split at h
    · next hc =>
      cases h
      obtain ⟨ha, hc, he⟩ := hc
      have h1 := hx.1 a rfl; have h2 := hx.2 b rfl
      have h3 := hy.1 c rfl; have h4 := hy.2 d rfl
      obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b by omega)
      obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c by omega)
      obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d by omega)
      have hlo : a / d ≤ x / y := Nat.div_le_div (by omega) (by omega) (by omega)
      have hhi : x / y ≤ b / c := Nat.div_le_div (by omega) (by omega) (by omega)
      have he : a / d = b / c := by exact_mod_cast he
      exact_mod_cast (show x / y = a / d by omega)
    · simp at h
  · simp at h

section

variable {get : Nat → Dom} {f : Nat → Int} (hf : ∀ j, (get j).Allows (f j)) {i a b w x y : Nat}
include hf

omit hf in
theorem word_sound {n : Nat} (hi : f i = n) :
    ∀ z ∈ impliedWord get i (.word w n) [], z.2.Allows (f z.1) := by
  simp only [impliedWord, List.mem_cons, List.not_mem_nil, or_false, forall_eq, hi]
  exact Dom.allows_natCast.2 ⟨mem_point.2 rfl, Bits.has_exact _ _⟩

theorem wordNot_sound (ha : f a = x) (hx : x < 2 ^ w) (hi : f i = (2 ^ w - 1 - x : Nat)) :
    ∀ z ∈ impliedWord get i (.wordUnary .not w) [a], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a
  rw [hi] at hr; rw [ha] at ha'
  simp only [impliedWord, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    hi, ha]
  refine ⟨Dom.allows_invert ha' hx, ?_⟩
  have := Dom.allows_invert (w := w) hr (by have := Nat.two_pow_pos w; omega)
  rwa [show 2 ^ w - 1 - (2 ^ w - 1 - x) = x by omega] at this

theorem wordNeg_sound (ha : f a = x) (hx : x < 2 ^ w) (hi : f i = ((2 ^ w - x) % 2 ^ w : Nat)) :
    ∀ z ∈ impliedWord get i (.wordUnary .neg w) [a], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a
  rw [hi] at hr; rw [ha] at ha'
  simp only [impliedWord, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    hi, ha]
  refine ⟨Dom.allows_negate ha' hx, ?_⟩
  have := Dom.allows_negate (w := w) hr (Nat.mod_lt _ (Nat.two_pow_pos w))
  rwa [show (2 ^ w - (2 ^ w - x) % 2 ^ w) % 2 ^ w = x by
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · simp
    · rw [Nat.mod_eq_of_lt (show 2 ^ w - x < 2 ^ w by omega),
        show 2 ^ w - (2 ^ w - x) = x by omega, Nat.mod_eq_of_lt hx]] at this

theorem wordLowest_sound (ha : f a = x) (hx : x < 2 ^ w) (hi : f i = (lowestFrom x 0 w : Nat)) :
    ∀ z ∈ impliedWord get i (.wordUnary .lowest w) [a], z.2.Allows (f z.1) := by
  have ha' := hf a
  rw [ha] at ha'
  simp only [impliedWord, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq, hi]
  refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
  · split
    · next n h =>
      obtain rfl := Dom.eq_of_point? ha' h
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, hi, Int.toNat_natCast]
      exact Dom.allows_itv.2 (mem_point.2 rfl)
    · simp
  · have := lowestFrom_le x w 0
    exact Dom.allows_itv.2 (mem_atMost.2 (by omega))
  · have := one_le_of_isTrue ha'.itv h
    have := lowestFrom_lt hx (by omega)
    exact Dom.allows_itv.2 (mem_atMost.2 (by omega))

theorem wordHighest_sound (ha : f a = x) (hx : x < 2 ^ w) (hi : f i = (x.log2 : Nat)) :
    ∀ z ∈ impliedWord get i (.wordUnary .highest w) [a], z.2.Allows (f z.1) := by
  have ha' := hf a
  rw [ha] at ha'
  simp only [impliedWord, List.forall_mem_append, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, hi]
  refine ⟨?_, ?_⟩
  · split
    · next n h =>
      obtain rfl := Dom.eq_of_point? ha' h
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, hi, Int.toNat_natCast]
      exact Dom.allows_itv.2 (mem_point.2 rfl)
    · simp
  · refine Dom.allows_itv.2 (mem_atMost.2 ?_)
    by_cases h : x = 0
    · simp [h]
    · have := (Nat.log2_lt h).2 hx
      omega

omit hf in
theorem mem_tighter_min {I J : Itv} {n : Int} (h : ∀ u, I.hi = some u → n ≤ u)
    (h' : ∀ u, J.hi = some u → n ≤ u) : ∀ u, tighter min I.hi J.hi = some u → n ≤ u := by
  intro u hu
  unfold tighter at hu
  split at hu
  · next p q hp hq => cases hu; exact le_min (h p hp) (h' q hq)
  · next p hp hq => cases hu; exact h _ hp
  · exact h' u hu

omit hf in
theorem mem_tighter_max {I J : Itv} {n : Int} (h : ∀ l, I.lo = some l → l ≤ n)
    (h' : ∀ l, J.lo = some l → l ≤ n) : ∀ l, tighter max I.lo J.lo = some l → l ≤ n := by
  intro u hu
  unfold tighter at hu
  split at hu
  · next p q hp hq => cases hu; exact max_le (h p hp) (h' q hq)
  · next p hp hq => cases hu; exact h _ hp
  · exact h' u hu

theorem wordAnd_sound (ha : f a = x) (hb : f b = y) (hi : f i = (x &&& y : Nat)) :
    ∀ z ∈ impliedWord get i (.wordBinary .and w) [a, b], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a; have hb' := hf b
  rw [hi] at hr; rw [ha] at ha'; rw [hb] at hb'
  simp only [impliedWord, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    hi, ha, hb]
  have h1 : x &&& y ≤ x := Nat.and_le_left
  have h2 : x &&& y ≤ y := Nat.and_le_right
  refine ⟨Dom.allows_natCast.2 ⟨mem_mk.2 ⟨by simp, mem_tighter_min ?_ ?_⟩,
      Bits.has_and ha'.bits' hb'.bits'⟩,
    Dom.allows_natCast.2 ⟨mem_mk.2 ⟨fun l hl => ?_, by simp⟩,
      Bits.has_andInv hr.bits' hb'.bits'⟩,
    Dom.allows_natCast.2 ⟨mem_mk.2 ⟨fun l hl => ?_, by simp⟩,
      Bits.has_andInv (by rw [Nat.and_comm]; exact hr.bits') ha'.bits'⟩⟩
  · intro u hu; have := ha'.itv.2 u hu; omega
  · intro u hu; have := hb'.itv.2 u hu; omega
  · have := hr.itv.1 l hl; omega
  · have := hr.itv.1 l hl; omega

theorem wordOr_sound (ha : f a = x) (hb : f b = y) (hi : f i = (x ||| y : Nat)) :
    ∀ z ∈ impliedWord get i (.wordBinary .or w) [a, b], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a; have hb' := hf b
  rw [hi] at hr; rw [ha] at ha'; rw [hb] at hb'
  simp only [impliedWord, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    hi, ha, hb]
  have h1 : x ≤ x ||| y := Nat.left_le_or
  have h2 : y ≤ x ||| y := Nat.right_le_or
  refine ⟨Dom.allows_natCast.2 ⟨mem_mk.2 ⟨mem_tighter_max ?_ ?_, by simp⟩,
      Bits.has_or ha'.bits' hb'.bits'⟩,
    Dom.allows_natCast.2 ⟨mem_mk.2 ⟨by simp, fun u hu => ?_⟩,
      Bits.has_orInv hr.bits' hb'.bits'⟩,
    Dom.allows_natCast.2 ⟨mem_mk.2 ⟨by simp, fun u hu => ?_⟩,
      Bits.has_orInv (by rw [Nat.or_comm]; exact hr.bits') ha'.bits'⟩⟩
  · intro l hl; have := ha'.itv.1 l hl; omega
  · intro l hl; have := hb'.itv.1 l hl; omega
  · have := hr.itv.2 u hu; omega
  · have := hr.itv.2 u hu; omega

theorem wordXor_sound (ha : f a = x) (hb : f b = y) (hi : f i = (x ^^^ y : Nat)) :
    ∀ z ∈ impliedWord get i (.wordBinary .xor w) [a, b], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a; have hb' := hf b
  rw [hi] at hr; rw [ha] at ha'; rw [hb] at hb'
  simp only [impliedWord, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    hi, ha, hb]
  refine ⟨Dom.allows_bits (Bits.has_xor ha'.bits' hb'.bits'), Dom.allows_bits ?_,
    Dom.allows_bits ?_⟩
  · have := Bits.has_xor hr.bits' hb'.bits'
    rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  · have := Bits.has_xor hr.bits' ha'.bits'
    rwa [Nat.xor_comm x y, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this

theorem wordAdd_sound (ha : f a = x) (hb : f b = y) (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hi : f i = ((x + y) % 2 ^ w : Nat)) :
    ∀ z ∈ impliedWord get i (.wordBinary .add w) [a, b], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a; have hb' := hf b
  rw [hi] at hr; rw [ha] at ha'; rw [hb] at hb'
  have hlt := Nat.mod_lt (x + y) (Nat.two_pow_pos w)
  simp only [impliedWord, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    hi, ha, hb]
  refine ⟨Dom.allows_natCast.2 ⟨?_, ?_⟩, Dom.allows_minus hr hb' hlt hy hx rfl,
    Dom.allows_minus hr ha' hlt hx hy (by rw [Nat.add_comm])⟩
  · rw [Int.natCast_mod, Nat.cast_add]
    exact mem_wrap (two_pow_pos' w) (mem_add ha'.itv hb'.itv)
  · simpa using Bits.has_add ha'.bits' hb'.bits' hx hy false

omit hf in
theorem mul_inverse {r k v : Nat} (hr : r = x * k % 2 ^ w) (hx : x < 2 ^ w)
    (h : k * v % 2 ^ w = 1 % 2 ^ w) : r * v % 2 ^ w = x := by
  rw [hr, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, h, ← Nat.mul_mod, Nat.mul_one,
    Nat.mod_eq_of_lt hx]

theorem impliedShift_sound {k : Nat} (ha : f a = x) (hi : f i = (x * 2 ^ k % 2 ^ w : Nat)) :
    ∀ z ∈ impliedShift get w i a k, z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a
  rw [hi] at hr; rw [ha] at ha'
  simp only [impliedShift, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, hi, ha]
  refine ⟨Dom.allows_natCast.2 ⟨?_, ?_⟩, Dom.allows_bits ?_⟩
  · rw [Int.natCast_mod, Nat.mul_comm, Nat.cast_mul]
    exact mem_wrap (two_pow_pos' w) (mem_scale ha'.itv)
  · refine Bits.has_low_of_mod (Bits.has_meet (Bits.has_shiftUp k ha'.bits' ?_) ?_)
      (Nat.mod_mod _ _)
    · exact Nat.mul_div_cancel _ (Nat.two_pow_pos k)
    · have := Bits.has_low_of_mod (w := k) (Bits.has_exact k 0) (m := x * 2 ^ k) (by simp)
      rwa [Bits.low_exact] at this
  · intro j
    have := hr.bits' (k + j)
    simp only [Bits.shiftDown, Bits.low, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
      Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    constructor <;> rintro ⟨h1, h2⟩ <;> simp_all

theorem wordMul_sound (ha : f a = x) (hb : f b = y) (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hi : f i = (x * y % 2 ^ w : Nat)) :
    ∀ z ∈ impliedWord get i (.wordBinary .mul w) [a, b], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a; have hb' := hf b
  rw [hi] at hr; rw [ha] at ha'; rw [hb] at hb'
  simp only [impliedWord, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, fun hsmall => ⟨?_, ?_⟩⟩
  · rw [hi]
    refine Dom.allows_natCast.2 ⟨?_, Bits.has_mul ha'.bits' hb'.bits'⟩
    rw [Int.natCast_mod, Nat.cast_mul]
    exact mem_wrap (two_pow_pos' w) (mem_mul ha'.itv hb'.itv)
  · split
    · next k h =>
      split
      · simp
      simp only [forall_mem_given, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        beq_iff_eq, hb]
      intro hv
      have hk := Dom.eq_of_point? ha' h
      obtain rfl : k = (x : Int) := hk.symm
      have := Bits.has_mul (w := w) hr.bits' (Bits.has_exact w (inverse w x))
      rw [Int.toNat_natCast] at hv ⊢
      rw [mul_inverse (x := y) (by rw [Nat.mul_comm]) hy hv] at this
      exact Dom.allows_bits this
    · simp
  · split
    · next k h =>
      split
      · simp
      simp only [forall_mem_given, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        beq_iff_eq, ha]
      intro hv
      have hk := Dom.eq_of_point? hb' h
      obtain rfl : k = (y : Int) := hk.symm
      have := Bits.has_mul (w := w) hr.bits' (Bits.has_exact w (inverse w y))
      rw [Int.toNat_natCast] at hv ⊢
      rw [mul_inverse rfl hx hv] at this
      exact Dom.allows_bits this
    · simp
  · split
    · next k h =>
      obtain ⟨m, hm, hk⟩ := Option.bind_eq_some_iff.1 h
      obtain rfl : x = 2 ^ k := by exact_mod_cast (eq_of_point? ha'.itv hm).trans (exponent?_eq hk)
      exact impliedShift_sound hf hb (by rw [hi, Nat.mul_comm])
    · simp
  · split
    · next k h =>
      obtain ⟨m, hm, hk⟩ := Option.bind_eq_some_iff.1 h
      obtain rfl : y = 2 ^ k := by exact_mod_cast (eq_of_point? hb'.itv hm).trans (exponent?_eq hk)
      exact impliedShift_sound hf ha hi
    · simp
  all_goals
    simp only [Option.any_eq_true, decide_eq_true_eq] at hsmall
    obtain ⟨u, hu, hlt⟩ := hsmall
    have := (mem_mul ha'.itv hb'.itv).2 u hu
    have hlt : x * y < 2 ^ w := by zify; push_cast at hlt ⊢; omega
    rw [Nat.mod_eq_of_lt hlt] at hr
    split
    · next k h =>
      simp only [forall_mem_given, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        bne_iff_ne, ha, hb]
      intro hk0
      refine Dom.allows_itv.2 (mem_unscale hk0 ?_)
      first
        | rw [← eq_of_point? ha'.itv h]; exact_mod_cast hr.itv
        | rw [← eq_of_point? hb'.itv h, mul_comm]; exact_mod_cast hr.itv
    · simp

theorem wordUdiv_sound (ha : f a = x) (hb : f b = y)
    (hi : f i = (if y = 0 then 2 ^ w - 1 else x / y : Nat)) :
    ∀ z ∈ impliedWord get i (.wordBinary .udiv w) [a, b], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a; have hb' := hf b
  rw [hi] at hr; rw [ha] at ha'; rw [hb] at hb'
  simp only [impliedWord, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, ?_⟩
  · have hy := one_le_of_isTrue hb'.itv h
    have hy0 : 0 < y := by omega
    rw [ite_eq_right hy0.ne'] at hr hi
    rw [hi, ha]
    have hdiv := Nat.div_add_mod x y
    have hmod := Nat.mod_lt x hy0
    refine ⟨Dom.allows_itv.2 (mem_mk.2 ⟨fun l hl => ?_, fun u hu => ?_⟩),
      Dom.allows_itv.2 (mem_mk.2 ⟨fun l hl => ?_, fun u hu => ?_⟩)⟩
    · split at hl
      · next p q hp hq =>
        split at hl
        · next h0 =>
          cases hl
          have h1 := ha'.itv.1 p hp
          have h2 := hb'.itv.2 q hq
          obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h0
          obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
          exact_mod_cast Nat.div_le_div (by omega : p ≤ x) (by omega : y ≤ q) hy0.ne'
        · simp at hl
      · simp at hl
    · split at hu
      · next p q hp hq =>
        cases hu
        have h1 := ha'.itv.2 p hp
        have h2 := hb'.itv.1 q hq
        have h3 : 1 ≤ q := by
          unfold Itv.isTrue at h
          rw [hq] at h
          simpa using h
        obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
        obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
        exact_mod_cast Nat.div_le_div (by omega : x ≤ p) (by omega : q ≤ y) (by omega)
      · simp at hu
    · split at hl
      · next p q hp hq =>
        split at hl
        · next h0 =>
          cases hl
          have h1 := hr.itv.1 p hp
          have h2 := hb'.itv.1 q hq
          have h3 : 1 ≤ q := by
            unfold Itv.isTrue at h
            rw [hq] at h
            simpa using h
          have : p * q ≤ (x / y : Nat) * (y : Int) :=
            mul_le_mul h1 h2 (by omega) (by omega)
          have hx : (x / y : Nat) * (y : Int) ≤ x := by exact_mod_cast Nat.div_mul_le_self x y
          exact this.trans hx
        · simp at hl
      · simp at hl
    · split at hu
      · next p q hp hq =>
        cases hu
        have h1 := hr.itv.2 p hp
        have h2 := hb'.itv.2 q hq
        have h3 : ((x / y : Nat) + 1) * (y : Int) ≤ (p + 1) * q :=
          mul_le_mul (by linarith) h2 (by linarith) (by linarith [Int.natCast_nonneg (x / y)])
        have h4 : (x : Int) + 1 ≤ ((x / y : Nat) + 1) * (y : Int) := by
          have : x + 1 ≤ (x / y + 1) * y := by rw [Nat.add_mul, Nat.mul_comm (x / y)]; omega
          exact_mod_cast this
        omega
      · simp at hu
  · have := le_zero_of_isFalse hb'.itv h
    obtain rfl : y = 0 := by omega
    rw [hi]
    exact Dom.allows_itv.2 (mem_point.2 (by simp))
  · simp only [Option.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨u, hu, hlt⟩ := h
    have := hr.itv.2 u hu
    rw [hb]
    refine Dom.allows_itv.2 (mem_atLeast.2 ?_)
    by_contra hy
    obtain rfl : y = 0 := by omega
    simp only [ite_true] at this
    omega
  · split
    · next k h =>
      obtain ⟨m, hm, hk⟩ := Option.bind_eq_some_iff.1 h
      have h1 := eq_of_point? hb'.itv hm
      have h2 := exponent?_eq hk
      obtain rfl : y = 2 ^ k := by exact_mod_cast h1.trans h2
      have hpos := Nat.two_pow_pos k
      rw [ite_eq_right hpos.ne'] at hr hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha]
      exact ⟨Dom.allows_shiftDown ha' k, Dom.allows_narrow (Dom.allows_unshiftDown hr) w⟩
    · simp

theorem wordUrem_sound (ha : f a = x) (hb : f b = y) (hi : f i = (x % y : Nat)) :
    ∀ z ∈ impliedWord get i (.wordBinary .urem w) [a, b], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a; have hb' := hf b
  rw [hi] at hr; rw [ha] at ha'; rw [hb] at hb'
  have hle := Nat.mod_le x y
  simp only [impliedWord, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha, hb]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩, fun h => ?_⟩, ?_⟩, ?_⟩
  · refine Dom.allows_itv.2 (mem_mk.2 ⟨by simp, fun u hu => ?_⟩)
    have := ha'.itv.2 u hu; omega
  · refine Dom.allows_itv.2 (mem_mk.2 ⟨fun l hl => ?_, by simp⟩)
    have := hr.itv.1 l hl; omega
  · refine Dom.allows_itv.2 (mem_mk.2 ⟨by simp, fun u hu => ?_⟩)
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hu
    have := one_le_of_isTrue hb'.itv h
    have := Nat.mod_lt x (show 0 < y by omega)
    have := hb'.itv.2 v hv; omega
  · refine Dom.allows_itv.2 (mem_mk.2 ⟨fun l hl => ?_, by simp⟩)
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hl
    have := one_le_of_isTrue hb'.itv h
    have := Nat.mod_lt x (show 0 < y by omega)
    have := hr.itv.1 m hm; omega
  · have : x % y = x := by
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · have := le_zero_of_isFalse hb'.itv h
        obtain rfl : y = 0 := by omega
        exact Nat.mod_zero x
      · have := one_le_of_isTrue (mem_sub hb'.itv ha'.itv) h
        exact Nat.mod_eq_of_lt (by omega)
    rw [this] at hr ⊢
    exact ⟨ha', hr⟩
  · split
    · next k h =>
      obtain ⟨m, hm, hk⟩ := Option.bind_eq_some_iff.1 h
      have h1 := eq_of_point? hb'.itv hm
      have h2 := exponent?_eq hk
      obtain rfl : y = 2 ^ k := by exact_mod_cast h1.trans h2
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha]
      exact ⟨Dom.allows_lowBits ha' k,
        Dom.allows_bits (Bits.has_low_of_mod hr.bits' (Nat.mod_mod _ _).symm)⟩
    · simp
  · split
    · next q h =>
      have hq := quotient?_eq ha'.itv hb'.itv h
      have hdiv : q * (y : Int) + (x % y : Nat) = x := by
        rw [← hq, mul_comm]; exact_mod_cast Nat.div_add_mod x y
      simp only [List.forall_mem_append, forall_mem_given, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, hi, ha, hb, bne_iff_ne]
      refine ⟨⟨Dom.allows_itv.2 ?_, Dom.allows_itv.2 ?_⟩, fun h0 => Dom.allows_itv.2 ?_⟩
      · have := mem_sub ha'.itv (mem_scale (k := q) hb'.itv)
        rwa [show (x : Int) - q * y = (x % y : Nat) by omega] at this
      · have := mem_add hr.itv (mem_scale (k := q) hb'.itv)
        rwa [show ((x % y : Nat) : Int) + q * y = x by omega] at this
      · refine mem_unscale h0 ?_
        have := mem_sub ha'.itv hr.itv
        rwa [show (x : Int) - (x % y : Nat) = q * y by omega] at this
    · simp

theorem wordShl_sound (ha : f a = x) (hb : f b = y)
    (hi : f i = ((if y < w then x * 2 ^ y else 0) % 2 ^ w : Nat)) :
    ∀ z ∈ impliedWord get i (.wordBinary .shl w) [a, b], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a; have hb' := hf b
  rw [hi] at hr; rw [ha] at ha'; rw [hb] at hb'
  simp only [impliedWord, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq]
  refine ⟨fun h => ?_, ?_⟩
  · have := one_le_of_isTrue hr.itv h
    rw [hb]
    refine Dom.allows_itv.2 (mem_atMost.2 ?_)
    by_contra hy
    simp [show ¬ y < w by omega] at this
  · split
    · next k h =>
      obtain rfl : (y : Int) = k := eq_of_point? hb'.itv h
      split
      · next hk =>
        have hk : y < w := by omega
        rw [ite_eq_left hk] at hr hi
        exact impliedShift_sound hf ha (by rw [hi, Int.toNat_natCast])
      · next hk =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, hi]
        exact Dom.allows_itv.2 (mem_point.2 (by simp [show ¬ y < w by omega]))
    · simp

theorem wordLshr_sound (ha : f a = x) (hb : f b = y)
    (hi : f i = (if y < w then x / 2 ^ y else 0 : Nat)) :
    ∀ z ∈ impliedWord get i (.wordBinary .lshr w) [a, b], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a; have hb' := hf b
  rw [hi] at hr; rw [ha] at ha'; rw [hb] at hb'
  have hle : (if y < w then x / 2 ^ y else 0) ≤ x := by
    split
    · exact Nat.div_le_self ..
    · exact Nat.zero_le _
  simp only [impliedWord, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨fun h => ?_, ?_, ?_⟩, ?_⟩
  · have := one_le_of_isTrue hr.itv h
    rw [hb]
    refine Dom.allows_itv.2 (mem_atMost.2 ?_)
    by_contra hy
    simp [show ¬ y < w by omega] at this
  · rw [hi]
    refine Dom.allows_itv.2 (mem_mk.2 ⟨by simp, fun u hu => ?_⟩)
    have := ha'.itv.2 u hu; omega
  · rw [ha]
    refine Dom.allows_itv.2 (mem_mk.2 ⟨fun l hl => ?_, by simp⟩)
    have := hr.itv.1 l hl; omega
  · split
    · next k h =>
      obtain rfl : (y : Int) = k := eq_of_point? hb'.itv h
      split
      · next hk =>
        rw [ite_eq_left (show y < w by omega)] at hr hi
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha,
          Int.toNat_natCast]
        exact ⟨Dom.allows_shiftDown ha' y, Dom.allows_narrow (Dom.allows_unshiftDown hr) w⟩
      · next hk =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, hi]
        exact Dom.allows_itv.2 (mem_point.2 (by simp [show ¬ y < w by omega]))
    · simp

theorem concat_sound (ha : f a = x) (hb : f b = y) (hy : y < 2 ^ w)
    (hi : f i = (x * 2 ^ w + y : Nat)) :
    ∀ z ∈ impliedWord get i (.concat w) [a, b], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a; have hb' := hf b
  rw [hi] at hr; rw [ha] at ha'; rw [hb] at hb'
  have hdiv : (x * 2 ^ w + y) / 2 ^ w = x := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hy, Nat.add_zero]
  have hmod : (x * 2 ^ w + y) % 2 ^ w = y := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  simp only [impliedWord, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    hi, ha, hb]
  refine ⟨Dom.allows_natCast.2 ⟨?_, Bits.has_meet (Bits.has_shiftUp w ha'.bits' hdiv)
    (Bits.has_low_of_mod hb'.bits' (by rw [hmod, Nat.mod_eq_of_lt hy]))⟩, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.mul_comm, Nat.cast_mul]
    exact mem_add (mem_scale ha'.itv) hb'.itv
  · have := Dom.allows_shiftDown hr w
    rwa [hdiv] at this
  · have := Dom.allows_lowBits hr w
    rwa [hmod] at this

theorem extract_sound {h l : Nat} (hl : l ≤ h) (ha : f a = x)
    (hi : f i = (x / 2 ^ l % 2 ^ (h + 1 - l) : Nat)) :
    ∀ z ∈ impliedWord get i (.extract h l) [a], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a
  rw [hi] at hr; rw [ha] at ha'
  simp only [impliedWord, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha]
  refine ⟨⟨Dom.allows_lowBits (Dom.allows_shiftDown ha' l) _, Dom.allows_bits ?_⟩, fun hsmall => ?_⟩
  · exact Bits.has_shiftUp l (Bits.has_low_of_mod hr.bits' (Nat.mod_mod _ _).symm) rfl
  · simp only [Option.any_eq_true, decide_eq_true_eq] at hsmall
    obtain ⟨u, hu, hlt⟩ := hsmall
    have := ha'.itv.2 u hu
    have hx : x < 2 ^ l * 2 ^ (h + 1 - l) := by
      rw [← Nat.pow_add, show l + (h + 1 - l) = h + 1 by omega]; omega
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx)] at hr
    exact Dom.allows_unshiftDown hr

theorem zeroExtend_sound {k : Nat} (ha : f a = x) (hi : f i = x) :
    ∀ z ∈ impliedWord get i (.zeroExtend k) [a], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a
  rw [hi] at hr; rw [ha] at ha'
  simp only [impliedWord, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    hi, ha]
  exact ⟨ha', Dom.allows_natCast.2 ⟨hr.itv, Bits.has_low hr.bits'⟩⟩

theorem intToWord_sound {n : Int} (ha : f a = n) (hi : f i = n % (2 ^ w : Nat)) :
    ∀ z ∈ impliedWord get i (.intToWord w) [a], z.2.Allows (f z.1) := by
  have ha' := hf a
  rw [ha] at ha'
  simp only [impliedWord, List.mem_cons, List.not_mem_nil, or_false, forall_eq, hi]
  exact Dom.allows_itv.2 (mem_wrap (two_pow_pos' w) ha'.itv)

omit hf in
/-- The highest bit says whether a number is in the upper half. -/
theorem testBit_top (hx : x < 2 ^ w) : x.testBit (w - 1) = decide (2 ^ (w - 1) ≤ x) := by
  cases w with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    simp
  | succ v =>
    rw [Nat.add_sub_cancel]
    by_cases h : 2 ^ v ≤ x
    · rw [Nat.pow_succ] at hx
      have := Nat.testBit_two_pow_mul_add 1 (show x - 2 ^ v < 2 ^ v by omega) v
      rw [Nat.mul_one, Nat.add_sub_cancel' h] at this
      simp [this, h]
    · simp [h, Nat.testBit_lt_two_pow (Nat.lt_of_not_le h)]

omit hf in
theorem testBit_signExtend (k : Nat) (hx : x < 2 ^ w) (j : Nat) :
    (signExtend w k x).testBit j =
      if j < w - 1 then x.testBit j else decide (j < k + w) && x.testBit (w - 1) := by
  have htop := testBit_top hx
  unfold signExtend
  split
  · next h =>
    split
    · rfl
    · next hj =>
      have : 2 ^ (w - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), htop]
      simp [h]
  · next h =>
    have hle : 2 ^ (w - 1) ≤ x := by omega
    have hw : w ≠ 0 := by
      rintro rfl
      simp at hx hle; omega
    have : x + (2 ^ (k + w) - 2 ^ w) = 2 ^ w * (2 ^ k - 1) + x := by
      rw [Nat.pow_add, Nat.mul_sub, Nat.mul_one, Nat.mul_comm (2 ^ k), Nat.add_comm]
    rw [this, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_sub_one, htop]
    by_cases h1 : j < w - 1
    · simp [h1, show j < w by omega]
    · by_cases h2 : j < w
      · obtain rfl : j = w - 1 := by omega
        simp [h2, htop, hle]; omega
      · simp only [h1, h2, reduceIte, hle, decide_true, Bool.and_true, decide_eq_decide]
        omega

theorem signExtend_sound {k : Nat} (ha : f a = x) (hx : x < 2 ^ w)
    (hi : f i = signExtend w k x) :
    ∀ z ∈ impliedWord get i (.signExtend w k) [a], z.2.Allows (f z.1) := by
  have hr := hf i; have ha' := hf a
  rw [hi] at hr; rw [ha] at ha'
  have hbit := testBit_signExtend k hx
  have htop := testBit_top hx
  simp only [impliedWord, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha, Bool.or_eq_true, bne_iff_ne]
  have hhigh (j : Nat) : (Bits.diff (Bits.mask (k + w)) (Bits.mask (w - 1))).testBit j =
      (decide (j < k + w) && !decide (j < w - 1)) := by simp
  generalize Bits.diff (Bits.mask (k + w)) (Bits.mask (w - 1)) = high at hhigh
  -- A bit of the result at or above the highest of the argument is equal to it.
  have hone {n : Nat} (h : n &&& high ≠ 0) : ∃ j, n.testBit j = true ∧
      (signExtend w k x).testBit j = x.testBit (w - 1) := by
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true, hhigh, Bool.and_eq_true] at hj
    refine ⟨j, hj.1, ?_⟩
    have h1 : j < k + w := by simpa using hj.2.1
    have h2 : ¬ j < w - 1 := by simpa using hj.2.2
    rw [hbit, ite_eq_right h2]
    simp [h1]
  refine ⟨⟨⟨Dom.allows_bits fun j => ?_, Dom.allows_bits fun j => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
  · have := ha'.bits' j
    simp only [Bits.low, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> rw [hbit, ite_eq_left h1] <;> tauto
  · have := hr.bits' j
    rw [hbit] at this
    simp only [Bits.low, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> rw [ite_eq_left h1] at this <;> tauto
  · have h1 : x.testBit (w - 1) = true := by
      rcases h with h | h
      · exact (ha'.bits' _).1 h
      · obtain ⟨j, hj, he⟩ := hone h
        rw [← he]; exact (hr.bits' j).1 hj
    have hle : 2 ^ (w - 1) ≤ x := by simpa [htop] using h1
    have heq : ((signExtend w k x : Nat) : Int) = x + ((2 ^ (k + w) - 2 ^ w : Nat) : Int) := by
      unfold signExtend
      rw [ite_eq_right (by omega), Nat.cast_add]
    refine ⟨Dom.allows_natCast.2 ⟨heq ▸ mem_add ha'.itv (mem_point.2 rfl), fun j => ?_⟩,
      Dom.allows_natCast.2 ⟨?_, Bits.has_ones.2 h1⟩⟩
    · rw [hhigh, hbit]
      by_cases hj : j < w - 1 <;> simp [hj, h1]
    · have := mem_sub hr.itv (mem_point.2 (rfl : ((2 ^ (k + w) - 2 ^ w : Nat) : Int) = _))
      rwa [heq, Int.add_sub_cancel] at this
  · have h1 : x.testBit (w - 1) = false := by
      rcases h with h | h
      · exact (ha'.bits' _).2 h
      · obtain ⟨j, hj, he⟩ := hone h
        rw [← he]; exact (hr.bits' j).2 hj
    have hlt : x < 2 ^ (w - 1) := by simpa [htop] using h1
    have heq : signExtend w k x = x := by unfold signExtend; rw [ite_eq_left hlt]
    refine ⟨Dom.allows_natCast.2 ⟨by rw [heq]; exact ha'.itv, fun j => ?_⟩,
      Dom.allows_natCast.2 ⟨by have := hr.itv; rwa [heq] at this, Bits.has_zeros.2 h1⟩⟩
    rw [hhigh, hbit]
    by_cases hj : j < w - 1 <;> simp [hj, h1]

end

end Eremos
