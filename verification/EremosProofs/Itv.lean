import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Eremos.Itv

/-!
# Interval arithmetic is sound

Each operation on intervals returns one that contains every result: if `n ∈ I`
and `m ∈ J`, then `n + m ∈ I.add J`, and so on.
-/

namespace Eremos.Itv

instance : Membership Int Itv where
  mem I n := (∀ l, I.lo = some l → l ≤ n) ∧ (∀ h, I.hi = some h → n ≤ h)

theorem mem_def {n : Int} {I : Itv} :
    n ∈ I ↔ (∀ l, I.lo = some l → l ≤ n) ∧ (∀ h, I.hi = some h → n ≤ h) := Iff.rfl

@[simp] theorem mem_mk {n : Int} {lo hi : Option Int} :
    n ∈ (⟨lo, hi⟩ : Itv) ↔ (∀ l, lo = some l → l ≤ n) ∧ (∀ h, hi = some h → n ≤ h) := Iff.rfl

theorem mem_top (n : Int) : n ∈ top := by simp [top]

theorem mem_default (n : Int) : n ∈ (default : Itv) := by
  simp [show (default : Itv) = ⟨none, none⟩ from rfl]

theorem mem_point {n m : Int} : n ∈ point m ↔ n = m := by
  simp only [point, mem_mk, Option.some.injEq, forall_eq']; omega

theorem mem_atLeast {n m : Int} : n ∈ atLeast m ↔ m ≤ n := by simp [atLeast]

theorem mem_atMost {n m : Int} : n ∈ atMost m ↔ n ≤ m := by simp [atMost]

theorem mem_inter {n : Int} {I J : Itv} : n ∈ I.inter J ↔ n ∈ I ∧ n ∈ J := by
  rcases I with ⟨_ | a, _ | b⟩ <;> rcases J with ⟨_ | c, _ | d⟩ <;>
    simp [inter, tighter] <;> omega

theorem not_mem_of_isEmpty {n : Int} {I : Itv} (h : I.isEmpty = true) : n ∉ I := by
  rcases I with ⟨_ | a, _ | b⟩ <;> simp_all [isEmpty]
  omega

theorem eq_of_point? {n k : Int} {I : Itv} (hn : n ∈ I) (h : I.point? = some k) : n = k := by
  rcases I with ⟨_ | a, _ | b⟩ <;> simp_all [point?]
  omega

theorem eq_of_overlap {I J : Itv} {m n : Int} (hI : I.point? = some m) (hJ : J.point? = some n)
    (h : (I.inter J).isEmpty = false) : m = n := by
  rcases I with ⟨_ | a, _ | b⟩ <;> rcases J with ⟨_ | c, _ | d⟩ <;>
    simp_all [point?, inter, tighter, isEmpty]

theorem mem_hull {n : Int} {I J : Itv} (h : n ∈ I ∨ n ∈ J) : n ∈ I.hull J := by
  rcases I with ⟨_ | a, _ | b⟩ <;> rcases J with ⟨_ | c, _ | d⟩ <;>
    simp_all [hull, both] <;> omega

theorem mem_add {n m : Int} {I J : Itv} (hn : n ∈ I) (hm : m ∈ J) : n + m ∈ I.add J := by
  rcases I with ⟨_ | a, _ | b⟩ <;> rcases J with ⟨_ | c, _ | d⟩ <;>
    simp_all [add, both] <;> omega

theorem mem_neg {n : Int} {I : Itv} (hn : n ∈ I) : -n ∈ I.neg := by
  rcases I with ⟨_ | a, _ | b⟩ <;> simp_all [neg]

theorem mem_sub {n m : Int} {I J : Itv} (hn : n ∈ I) (hm : m ∈ J) : n - m ∈ I.sub J := by
  rw [Int.sub_eq_add_neg]; exact mem_add hn (mem_neg hm)

theorem mem_scale {n k : Int} {I : Itv} (hn : n ∈ I) : k * n ∈ I.scale k := by
  unfold scale
  split
  · next h => simp [h, mem_point]
  · split
    · next h =>
      rcases I with ⟨_ | a, _ | b⟩ <;> simp_all
    · next h0 h =>
      have hk : k < 0 := by omega
      rcases I with ⟨_ | a, _ | b⟩ <;> simp_all

theorem mem_unscale {n k : Int} {I : Itv} (hk : k ≠ 0) (hn : k * n ∈ I) : n ∈ I.unscale k := by
  have lower {l c : Int} (hc : 0 < c) (h : l ≤ c * n) : -(-l / c) ≤ n := by
    have : -n ≤ -l / c := (Int.le_ediv_iff_mul_le hc).2 (by linarith [mul_comm c n])
    omega
  have upper {u c : Int} (hc : 0 < c) (h : c * n ≤ u) : n ≤ u / c :=
    (Int.le_ediv_iff_mul_le hc).2 (by linarith [mul_comm c n])
  unfold unscale
  split
  · next h =>
    rcases I with ⟨_ | a, _ | b⟩ <;> simp_all
  · next h =>
    have hk' : 0 < -k := by omega
    have lower' {u : Int} (h : k * n ≤ u) : -(u / -k) ≤ n := by
      have := lower (l := -u) hk' (by linarith [neg_mul k n]); simpa using this
    have upper' {l : Int} (h : l ≤ k * n) : n ≤ -l / -k :=
      upper hk' (by linarith [neg_mul k n])
    rcases I with ⟨_ | a, _ | b⟩ <;> simp_all

/-- A product lies between the products of the bounds. -/
theorem mul_bounds {a b c d n m : Int} (h1 : a ≤ n) (h2 : n ≤ b) (h3 : c ≤ m) (h4 : m ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ n * m ∧
      n * m ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have key (x : Int) : min (x * c) (x * d) ≤ x * m ∧ x * m ≤ max (x * c) (x * d) := by
    rcases le_total 0 x with hx | hx
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 hx),
        (mul_le_mul_of_nonneg_left h4 hx).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 hx),
        (mul_le_mul_of_nonpos_left h3 hx).trans (le_max_left _ _)⟩
  have ha := key a
  have hb := key b
  rcases le_total 0 m with hm | hm
  · have l := mul_le_mul_of_nonneg_right h1 hm
    have u := mul_le_mul_of_nonneg_right h2 hm
    constructor <;> omega
  · have l := mul_le_mul_of_nonpos_right h1 hm
    have u := mul_le_mul_of_nonpos_right h2 hm
    constructor <;> omega

theorem mem_mul {n m : Int} {I J : Itv} (hn : n ∈ I) (hm : m ∈ J) : n * m ∈ I.mul J := by
  unfold mul
  split
  · next a b c d =>
    simp only [mem_mk, Option.some.injEq, forall_eq'] at hn hm ⊢
    exact mul_bounds hn.1 hn.2 hm.1 hm.2
  · split
    · next k h => rw [eq_of_point? hn h]; exact mem_scale hm
    · next k h _ => rw [eq_of_point? hm h, mul_comm]; exact mem_scale hn
    · split
      · next a c ha hc =>
        split
        · next h =>
          exact mem_atLeast.2 (mul_le_mul (hn.1 a ha) (hm.1 c hc) h.2 (h.1.trans (hn.1 a ha)))
        · exact mem_top _
      · exact mem_top _

theorem mem_div {n k : Int} {I : Itv} (hk : k ≠ 0) (hn : n ∈ I) : n / k ∈ I.div k := by
  unfold div
  split
  · next h =>
    rcases I with ⟨_ | a, _ | b⟩ <;> simp_all [Int.ediv_le_ediv]
  · next h =>
    have hk' : 0 < -k := by omega
    have anti {x y : Int} (hxy : x ≤ y) : y / k ≤ x / k := by
      have := Int.ediv_le_ediv hk' hxy
      rw [Int.ediv_neg, Int.ediv_neg] at this
      omega
    rcases I with ⟨_ | a, _ | b⟩ <;> simp_all

theorem mem_wrap {n m : Int} {I : Itv} (hm : 0 < m) (hn : n ∈ I) : n % m ∈ I.wrap m := by
  unfold wrap
  split
  · next l h =>
    split
    · next hq =>
      rw [mem_mk] at hn
      have h1 := hn.1 l rfl
      have h2 := hn.2 h rfl
      have h3 := Int.ediv_le_ediv hm h1
      have h4 := Int.ediv_le_ediv hm h2
      have e1 := Int.mul_ediv_add_emod l m
      have e2 := Int.mul_ediv_add_emod n m
      have e3 := Int.mul_ediv_add_emod h m
      have hln : l / m = n / m := by omega
      rw [hln] at e1; rw [← hq, hln] at e3
      simp only [mem_mk, Option.some.injEq, forall_eq']
      omega
    · exact mem_top _
  · exact mem_top _

theorem mem_without {n m : Int} {I : Itv} (hn : n ∈ I) (h : n ≠ m) : n ∈ I.without m := by
  unfold without
  split
  · next hl => have := hn.1 m hl; exact mem_atLeast.2 (by omega)
  · split
    · next hh => have := hn.2 m hh; exact mem_atMost.2 (by omega)
    · exact mem_top _

theorem one_le_of_isTrue {n : Int} {I : Itv} (hn : n ∈ I) (h : I.isTrue = true) : 1 ≤ n := by
  rcases I with ⟨_ | a, _⟩ <;> simp_all [isTrue]
  omega

theorem le_zero_of_isFalse {n : Int} {I : Itv} (hn : n ∈ I) (h : I.isFalse = true) : n ≤ 0 := by
  rcases I with ⟨_, _ | b⟩ <;> simp_all [isFalse]
  omega

end Eremos.Itv
