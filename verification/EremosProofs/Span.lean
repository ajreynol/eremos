import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Eremos.Span
import EremosProofs.Itv

/-!
# Arithmetic on intervals of real numbers is sound

Each operation returns an interval that contains every result.
-/

namespace Eremos

namespace Limit

/-- The number is within the lower end. -/
def Below (a : Limit) (x : ℝ) : Prop := (a.value : ℝ) ≤ x ∧ (a.strict = true → (a.value : ℝ) < x)

/-- The number is within the upper end. -/
def Above (a : Limit) (x : ℝ) : Prop := x ≤ a.value ∧ (a.strict = true → x < a.value)

variable {a b : Limit} {x y : ℝ}

theorem below_of (h : a.below b = true) (hb : b.Below x) : a.Below x := by
  simp only [below, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  rcases h with h | ⟨h, hs⟩
  · have : (a.value : ℝ) < b.value := by exact_mod_cast h
    exact ⟨this.le.trans hb.1, fun _ => this.trans_le hb.1⟩
  · refine ⟨h ▸ hb.1, fun ha => ?_⟩
    rw [h]
    exact hb.2 (hs.resolve_left (by simp [ha]))

theorem above_of (h : a.above b = true) (hb : b.Above x) : a.Above x := by
  simp only [above, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  rcases h with h | ⟨h, hs⟩
  · have : (b.value : ℝ) < a.value := by exact_mod_cast h
    exact ⟨hb.1.trans this.le, fun _ => hb.1.trans_lt this⟩
  · refine ⟨h ▸ hb.1, fun ha => ?_⟩
    rw [h]
    exact hb.2 (hs.resolve_left (by simp [ha]))

theorem below_total (h : a.below b = false) : b.below a = true := by
  simp only [below, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h.1.lt_or_eq with hlt | heq
  · exact .inl hlt
  · refine .inr ⟨heq, ?_⟩
    rcases h.2 with h | h
    · exact absurd heq.symm h
    · cases ha : a.strict <;> simp_all

theorem above_total (h : a.above b = false) : b.above a = true := by
  simp only [above, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h.1.lt_or_eq with hlt | heq
  · exact .inl hlt
  · refine .inr ⟨heq.symm, ?_⟩
    rcases h.2 with h | h
    · exact absurd heq h
    · cases ha : a.strict <;> simp_all

theorem above_opposite (h : ¬ a.Below x) : a.opposite.Above x := by
  simp only [Below, not_and_or, not_le, Classical.not_imp, not_lt] at h
  rcases h with h | ⟨hs, h⟩
  · exact ⟨h.le, fun _ => h⟩
  · exact ⟨h, fun h' => by simp [opposite, hs] at h'⟩

theorem below_opposite (h : ¬ a.Above x) : a.opposite.Below x := by
  simp only [Above, not_and_or, not_le, Classical.not_imp, not_lt] at h
  rcases h with h | ⟨hs, h⟩
  · exact ⟨h.le, fun _ => h⟩
  · exact ⟨h, fun h' => by simp [opposite, hs] at h'⟩

theorem below_add (ha : a.Below x) (hb : b.Below y) : (a.add b).Below (x + y) := by
  refine ⟨by push_cast [add, Rational.add_eq]; exact add_le_add ha.1 hb.1, fun h => ?_⟩
  simp only [add, Bool.or_eq_true] at h
  push_cast [add, Rational.add_eq]
  rcases h with h | h
  · linarith [ha.2 h, hb.1]
  · linarith [ha.1, hb.2 h]

theorem above_add (ha : a.Above x) (hb : b.Above y) : (a.add b).Above (x + y) := by
  refine ⟨by push_cast [add, Rational.add_eq]; exact add_le_add ha.1 hb.1, fun h => ?_⟩
  simp only [add, Bool.or_eq_true] at h
  push_cast [add, Rational.add_eq]
  rcases h with h | h
  · linarith [ha.2 h, hb.1]
  · linarith [ha.1, hb.2 h]

variable {k : Rat}

theorem below_scale (hk : 0 < k) (ha : a.Below x) : (a.scale k).Below (k * x) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast hk
  exact ⟨by push_cast [scale, Rational.mul_eq]; exact mul_le_mul_of_nonneg_left ha.1 hk.le,
    fun h => by push_cast [scale, Rational.mul_eq]; exact mul_lt_mul_of_pos_left (ha.2 h) hk⟩

theorem above_scale (hk : 0 < k) (ha : a.Above x) : (a.scale k).Above (k * x) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast hk
  exact ⟨by push_cast [scale, Rational.mul_eq]; exact mul_le_mul_of_nonneg_left ha.1 hk.le,
    fun h => by push_cast [scale, Rational.mul_eq]; exact mul_lt_mul_of_pos_left (ha.2 h) hk⟩

theorem below_scale_neg (hk : k < 0) (ha : a.Above x) : (a.scale k).Below (k * x) := by
  have hk : (k : ℝ) < 0 := by exact_mod_cast hk
  exact ⟨by push_cast [scale, Rational.mul_eq]; exact mul_le_mul_of_nonpos_left ha.1 hk.le,
    fun h => by push_cast [scale, Rational.mul_eq]; exact mul_lt_mul_of_neg_left (ha.2 h) hk⟩

theorem above_scale_neg (hk : k < 0) (ha : a.Below x) : (a.scale k).Above (k * x) := by
  have hk : (k : ℝ) < 0 := by exact_mod_cast hk
  exact ⟨by push_cast [scale, Rational.mul_eq]; exact mul_le_mul_of_nonpos_left ha.1 hk.le,
    fun h => by push_cast [scale, Rational.mul_eq]; exact mul_lt_mul_of_neg_left (ha.2 h) hk⟩

theorem below_point {q : Rat} : ({ value := q } : Limit).Below q := ⟨le_rfl, by simp⟩
theorem above_point {q : Rat} : ({ value := q } : Limit).Above q := ⟨le_rfl, by simp⟩

end Limit

namespace Span

instance : Membership ℝ Span where
  mem S x := (∀ l, S.lo = some l → l.Below x) ∧ ∀ h, S.hi = some h → h.Above x

variable {S T : Span} {x y : ℝ}

theorem mem_def : x ∈ S ↔ (∀ l, S.lo = some l → l.Below x) ∧ ∀ h, S.hi = some h → h.Above x := Iff.rfl

@[simp] theorem mem_mk {lo hi : Option Limit} :
    x ∈ (⟨lo, hi⟩ : Span) ↔ (∀ l, lo = some l → l.Below x) ∧ ∀ h, hi = some h → h.Above x := Iff.rfl

theorem mem_top (x : ℝ) : x ∈ top := by simp [top]

theorem mem_lower {l : Limit} (h : l.Below x) : x ∈ (⟨some l, none⟩ : Span) := by simpa using h
theorem mem_upper {l : Limit} (h : l.Above x) : x ∈ (⟨none, some l⟩ : Span) := by simpa using h

theorem mem_point (q : Rat) : (q : ℝ) ∈ point q := by
  simp [point, Limit.below_point, Limit.above_point]

theorem mem_inter (hS : x ∈ S) (hT : x ∈ T) : x ∈ S.inter T := by
  obtain ⟨_ | a, _ | b⟩ := S <;> obtain ⟨_ | c, _ | d⟩ := T <;>
    simp only [inter, tighter, mem_mk, reduceCtorEq, false_implies, implies_true, Option.some.injEq,
      forall_eq', true_and, and_true] at hS hT ⊢ <;>
    first
      | exact hS
      | exact hT
      | exact ⟨hS, hT⟩
      | exact ⟨hT, hS⟩
      | (split <;> tauto)
      | (constructor <;> split <;> tauto)

theorem mem_hull (h : x ∈ S ∨ x ∈ T) : x ∈ S.hull T := by
  refine ⟨fun l hl => ?_, fun u hu => ?_⟩
  · cases ha : S.lo <;> cases hb : T.lo <;> simp only [hull, both, ha, hb, reduceCtorEq] at hl
    next a b =>
    rw [Option.some.injEq] at hl
    subst hl
    split
    · next hab => exact h.elim (·.1 a ha) fun h => Limit.below_of hab (h.1 b hb)
    · next hab =>
      exact h.elim (fun h => Limit.below_of (Limit.below_total (by simpa using hab)) (h.1 a ha))
        (·.1 b hb)
  · cases ha : S.hi <;> cases hb : T.hi <;> simp only [hull, both, ha, hb, reduceCtorEq] at hu
    next a b =>
    rw [Option.some.injEq] at hu
    subst hu
    split
    · next hab => exact h.elim (·.2 a ha) fun h => Limit.above_of hab (h.2 b hb)
    · next hab =>
      exact h.elim (fun h => Limit.above_of (Limit.above_total (by simpa using hab)) (h.2 a ha))
        (·.2 b hb)

/-- What it takes for two ends to have nothing between them. -/
theorem lt_of_isEmpty {l h : Limit} (he : isEmpty ⟨some l, some h⟩ = true) (hl : l.Below x)
    (hh : h.Above y) : y < x := by
  simp only [isEmpty, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  rcases he with he | ⟨he, hs | hs⟩
  · have : (h.value : ℝ) < l.value := by exact_mod_cast he
    linarith [hl.1, hh.1]
  · have := hh.1; rw [he] at this; linarith [hl.2 hs]
  · have := hh.2 hs; rw [he] at this; linarith [hl.1]

theorem not_mem_of_isEmpty (h : S.isEmpty = true) : x ∉ S := by
  intro hx
  obtain ⟨_ | a, _ | b⟩ := S
  · simp [isEmpty] at h
  · simp [isEmpty] at h
  · simp [isEmpty] at h
  · exact lt_irrefl x (lt_of_isEmpty h (hx.1 _ rfl) (hx.2 _ rfl))

theorem eq_of_point? {q : Rat} (hx : x ∈ S) (h : S.point? = some q) : x = q := by
  unfold point? at h
  split at h
  · next l u =>
    split at h
    · next hlu =>
      subst hlu
      rw [Option.some.injEq] at h
      subst h
      exact le_antisymm (hx.2 _ rfl).1 (hx.1 _ rfl).1
    · simp at h
  · simp at h

theorem mem_add (hx : x ∈ S) (hy : y ∈ T) : x + y ∈ S.add T := by
  refine ⟨fun l hl => ?_, fun u hu => ?_⟩
  · cases ha : S.lo <;> cases hb : T.lo <;> simp only [add, both, ha, hb, reduceCtorEq] at hl
    rw [Option.some.injEq] at hl
    exact hl ▸ Limit.below_add (hx.1 _ ha) (hy.1 _ hb)
  · cases ha : S.hi <;> cases hb : T.hi <;> simp only [add, both, ha, hb, reduceCtorEq] at hu
    rw [Option.some.injEq] at hu
    exact hu ▸ Limit.above_add (hx.2 _ ha) (hy.2 _ hb)

theorem mem_scale {k : Rat} (hx : x ∈ S) : (k : ℝ) * x ∈ S.scale k := by
  unfold scale
  split
  · next h => subst h; simpa using mem_point 0
  · split
    · next h =>
      refine mem_mk.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hl
        exact Limit.below_scale h (hx.1 a ha)
      · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hu
        exact Limit.above_scale h (hx.2 a ha)
    · next h0 h =>
      have h : k < 0 := lt_of_le_of_ne (not_lt.1 h) h0
      refine mem_mk.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hl
        exact Limit.below_scale_neg h (hx.2 a ha)
      · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hu
        exact Limit.above_scale_neg h (hx.1 a ha)

theorem mem_mulNonneg (hx : x ∈ S) (hy : y ∈ T) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hS : ∀ l, S.lo = some l → 0 ≤ l.value) (hT : ∀ l, T.lo = some l → 0 ≤ l.value) :
    x * y ∈ S.mulNonneg T := by
  refine ⟨fun l hl => ?_, fun u hu => ?_⟩
  · cases ha : S.lo <;> cases hb : T.lo <;>
      simp only [mulNonneg, both, ha, hb, reduceCtorEq] at hl
    next a b =>
    rw [Option.some.injEq] at hl
    subst hl
    have ha0 : (0 : ℝ) ≤ a.value := by exact_mod_cast hS a ha
    have hb0 : (0 : ℝ) ≤ b.value := by exact_mod_cast hT b hb
    have hxa := hx.1 a ha
    have hyb := hy.1 b hb
    refine ⟨by push_cast; exact mul_le_mul hxa.1 hyb.1 hb0 hx0, fun h => ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    push_cast
    rcases h with ⟨hs, h⟩ | ⟨hs, h⟩
    · have hy1 : 0 < y := h.elim (fun h => hb0.trans_lt (hyb.2 h)) fun h =>
        lt_of_lt_of_le (by exact_mod_cast h) hyb.1
      exact (mul_le_mul_of_nonneg_left hyb.1 ha0).trans_lt (mul_lt_mul_of_pos_right (hxa.2 hs) hy1)
    · have hx1 : 0 < x := h.elim (fun h => ha0.trans_lt (hxa.2 h)) fun h =>
        lt_of_lt_of_le (by exact_mod_cast h) hxa.1
      exact (mul_le_mul_of_nonneg_right hxa.1 hb0).trans_lt (mul_lt_mul_of_pos_left (hyb.2 hs) hx1)
  · cases ha : S.hi <;> cases hb : T.hi <;>
      simp only [mulNonneg, both, ha, hb, reduceCtorEq] at hu
    next a b =>
    rw [Option.some.injEq] at hu
    subst hu
    have hxa := hx.2 a ha
    have hyb := hy.2 b hb
    refine ⟨by push_cast; exact mul_le_mul hxa.1 hyb.1 hy0 (hx0.trans hxa.1), fun h => ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    push_cast
    rcases h with ⟨hs, h⟩ | ⟨hs, h⟩
    · have h : (0 : ℝ) < b.value := by exact_mod_cast h
      exact (mul_le_mul_of_nonneg_left hyb.1 hx0).trans_lt (mul_lt_mul_of_pos_right (hxa.2 hs) h)
    · have h : (0 : ℝ) < a.value := by exact_mod_cast h
      exact (mul_le_mul_of_nonneg_right hxa.1 hy0).trans_lt (mul_lt_mul_of_pos_left (hyb.2 hs) h)

/-- The end of a half is not negative. -/
theorem nonneg_part (S : Span) (n : Bool) : ∀ l, (S.part n).lo = some l → 0 ≤ l.value := by
  intro l hl
  unfold part at hl
  generalize (if n then S.scale (-1) else S) = T at hl
  cases ha : T.lo with
  | none =>
    simp only [inter, tighter, ha, Option.some.injEq] at hl
    subst hl
    exact le_rfl
  | some a =>
    simp only [inter, tighter, ha, Option.some.injEq] at hl
    subst hl
    split
    · exact le_rfl
    · next h =>
      simp only [Limit.below, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, not_or] at h
      exact not_lt.1 h.1

/-- Every number is not negative, or its opposite is not. -/
theorem mem_part (hx : x ∈ S) :
    ∃ n : Bool, (if n then -x else x) ∈ S.part n ∧ 0 ≤ (if n then -x else x) := by
  have h0 : ∀ {z : ℝ}, 0 ≤ z → z ∈ (⟨some { value := 0 }, none⟩ : Span) := fun h =>
    mem_lower ⟨by simpa using h, by simp⟩
  rcases le_total 0 x with h | h
  · exact ⟨false, mem_inter hx (h0 h), h⟩
  · refine ⟨true, mem_inter ?_ (h0 (by simpa using h)), by simpa using h⟩
    simpa using mem_scale (k := -1) hx

theorem mem_foldl_hull {parts : List Span} (h : x ∈ S ∨ ∃ T ∈ parts, x ∈ T) :
    x ∈ parts.foldl hull S := by
  induction parts generalizing S with
  | nil => simpa using h
  | cons T parts ih =>
    rw [List.foldl_cons]
    refine ih ?_
    rcases h with h | ⟨U, hU, h⟩
    · exact .inl (mem_hull (.inl h))
    · rcases List.mem_cons.1 hU with rfl | hU
      · exact .inl (mem_hull (.inr h))
      · exact .inr ⟨U, hU, h⟩

theorem mem_mul (hx : x ∈ S) (hy : y ∈ T) : x * y ∈ S.mul T := by
  unfold mul
  split
  · next h => rw [eq_of_point? hx h]; exact mem_scale hy
  · next h _ => rw [eq_of_point? hy h, mul_comm]; exact mem_scale hx
  · split
    · exact mem_top _
    · obtain ⟨n, hn, hn0⟩ := mem_part hx
      obtain ⟨m, hm, hm0⟩ := mem_part hy
      have key : ∃ U, x * y ∈ U ∧ (if (S.part n).isEmpty || (T.part m).isEmpty then none
          else some (if n = m then mulNonneg (S.part n) (T.part m)
            else (mulNonneg (S.part n) (T.part m)).scale (-1))) = some U := by
        have h1 : (S.part n).isEmpty = false := by
          by_contra h; exact not_mem_of_isEmpty (by simpa using h) hn
        have h2 : (T.part m).isEmpty = false := by
          by_contra h; exact not_mem_of_isEmpty (by simpa using h) hm
        have h := mem_mulNonneg hn hm hn0 hm0 (nonneg_part S n) (nonneg_part T m)
        rw [h1, h2]
        refine ⟨_, ?_, rfl⟩
        split
        · next hnm =>
          subst hnm
          cases n <;> simpa using h
        · next hnm =>
          have := mem_scale (k := -1) h
          cases n <;> cases m <;> simp_all
      obtain ⟨U, hU, hsome⟩ := key
      have hmem : U ∈ [(false, false), (false, true), (true, false), (true, true)].filterMap
          fun (n, m) =>
            let (A, B) := (S.part n, T.part m)
            if A.isEmpty || B.isEmpty then none
            else some (if n = m then mulNonneg A B else (mulNonneg A B).scale (-1)) :=
        List.mem_filterMap.2 ⟨(n, m), by cases n <;> cases m <;> simp, hsome⟩
      dsimp only
      split
      · next h => rw [h] at hmem; cases hmem
      · next A rest h =>
        rw [h] at hmem
        refine mem_foldl_hull ?_
        rcases List.mem_cons.1 hmem with rfl | hmem
        · exact .inl hU
        · exact .inr ⟨U, hmem, hU⟩

theorem mem_without {q : Rat} (hx : x ∈ S) (h : x ≠ q) : x ∈ S.without q := by
  unfold without
  split
  · next hl => exact mem_lower ⟨(hx.1 _ hl).1, fun _ => lt_of_le_of_ne (hx.1 _ hl).1 h.symm⟩
  · split
    · next hu => exact mem_upper ⟨(hx.2 _ hu).1, fun _ => lt_of_le_of_ne (hx.2 _ hu).1 h⟩
    · exact mem_top x

theorem pos_of_isPositive (h : S.isPositive = true) (hx : x ∈ S) : 0 < x := by
  obtain ⟨l, hl, h⟩ := (Option.any_eq_true _ _).1 h
  have hx := hx.1 l hl
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | ⟨h, hs⟩
  · exact lt_of_lt_of_le (by exact_mod_cast h) hx.1
  · have := hx.2 hs; rwa [h, Rat.cast_zero] at this

theorem neg_of_isNegative (h : S.isNegative = true) (hx : x ∈ S) : x < 0 := by
  obtain ⟨u, hu, h⟩ := (Option.any_eq_true _ _).1 h
  have hx := hx.2 u hu
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | ⟨h, hs⟩
  · exact lt_of_le_of_lt hx.1 (by exact_mod_cast h)
  · have := hx.2 hs; rwa [h, Rat.cast_zero] at this

theorem ne_zero_of_sign (h : (S.isPositive || S.isNegative) = true) (hx : x ∈ S) : x ≠ 0 :=
  (Bool.or_eq_true_iff.1 h).elim (fun h => (pos_of_isPositive h hx).ne') fun h =>
    (neg_of_isNegative h hx).ne

theorem mem_inverse (hx : x ∈ S) : x⁻¹ ∈ S.inverse := by
  unfold inverse
  dsimp only
  split
  · next h =>
    rcases Bool.or_eq_true_iff.1 h with h | h
    · have h0 := pos_of_isPositive h hx
      refine mem_mk.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
      · split at hl
        · next b hb =>
          split at hl <;> cases hl
          have hb := hx.2 b hb
          refine ⟨by push_cast; exact inv_anti₀ h0 hb.1, fun hs => ?_⟩
          push_cast; exact inv_strictAnti₀ h0 (hb.2 hs)
        · cases hl
          exact ⟨by simpa using h0.le, fun _ => by simpa using h0⟩
      · split at hu
        · next b hb =>
          split at hu <;> cases hu
          next hb0 =>
          have hx := hx.1 b hb
          have hb1 : (0 : ℝ) < b.value := by
            obtain ⟨l, hl, hp⟩ := (Option.any_eq_true _ _).1 h
            obtain rfl := Option.some.inj (hb.symm.trans hl)
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
            exact_mod_cast hp.resolve_right fun h => hb0 h.1
          refine ⟨by push_cast; exact inv_anti₀ hb1 hx.1, fun hs => ?_⟩
          push_cast; exact inv_strictAnti₀ hb1 (hx.2 hs)
        · next hb =>
          obtain ⟨l, hl, _⟩ := (Option.any_eq_true _ _).1 h
          rw [hb] at hl; cases hl
    · have h0 := neg_of_isNegative h hx
      refine mem_mk.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
      · split at hl
        · next b hb =>
          split at hl <;> cases hl
          next hb0 =>
          have hx := hx.2 b hb
          have hb1 : (b.value : ℝ) < 0 := by
            obtain ⟨l, hl, hp⟩ := (Option.any_eq_true _ _).1 h
            obtain rfl := Option.some.inj (hb.symm.trans hl)
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
            exact_mod_cast hp.resolve_right fun h => hb0 h.1
          refine ⟨by push_cast; exact (inv_le_inv_of_neg hb1 h0).2 hx.1, fun hs => ?_⟩
          push_cast; exact (inv_lt_inv_of_neg hb1 h0).2 (hx.2 hs)
        · next hb =>
          obtain ⟨l, hl, _⟩ := (Option.any_eq_true _ _).1 h
          rw [hb] at hl; cases hl
      · split at hu
        · next b hb =>
          split at hu <;> cases hu
          have hb := hx.1 b hb
          have hb1 : (b.value : ℝ) < 0 := hb.1.trans_lt h0
          refine ⟨by push_cast; exact (inv_le_inv_of_neg h0 hb1).2 hb.1, fun hs => ?_⟩
          push_cast; exact (inv_lt_inv_of_neg h0 hb1).2 (hb.2 hs)
        · cases hu
          exact ⟨by simpa using h0.le, fun _ => by simpa using h0⟩
  · exact mem_top _

theorem mem_ofSquare {R : Span} (hR : x * x ∈ R) (hx : x ∈ S) : x ∈ R.ofSquare S := by
  have outer : x ∈ (match R.hi with
      | some h =>
        let r := rootNear h.value true
        if 0 ≤ r ∧ h.value ≤ r * r then
          let l : Limit := ⟨r, h.strict || h.value != r * r⟩
          ⟨some (l.scale (-1)), some l⟩
        else top
      | none => top : Span) := by
    split
    · next h hh =>
      dsimp only
      generalize rootNear h.value true = r
      split
      · next hr =>
        have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast hr.1
        have hr1 : (h.value : ℝ) ≤ r * r := by exact_mod_cast hr.2
        have hh := hR.2 h hh
        have habs : |x| ≤ r := abs_le_of_sq_le_sq (by nlinarith [hh.1]) hr0
        have hstrict : (h.strict || h.value != r * r) = true → |x| < r := by
          intro hs
          refine abs_lt_of_sq_lt_sq ?_ hr0
          rcases Bool.or_eq_true_iff.1 hs with hs | hs
          · nlinarith [hh.2 hs]
          · have : h.value < r * r := lt_of_le_of_ne hr.2 (by simpa using hs)
            have : (h.value : ℝ) < r * r := by exact_mod_cast this
            nlinarith [hh.1]
        have hl := abs_le.1 habs
        refine mem_mk.2 ⟨fun l hl' => ?_, fun u hu => ?_⟩
        · cases hl'
          exact ⟨by simpa [Limit.scale] using hl.1, fun hs => by
            simpa [Limit.scale] using (abs_lt.1 (hstrict (by simpa [Limit.scale] using hs))).1⟩
        · cases hu
          exact ⟨hl.2, fun hs => (abs_lt.1 (hstrict hs)).2⟩
      · exact mem_top _
    · exact mem_top _
  unfold ofSquare
  dsimp only at outer ⊢
  split
  · next l hl =>
    generalize rootNear l.value false = r
    split
    · next hr =>
      have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast hr.1
      have hr1 : (r : ℝ) * r ≤ l.value := by exact_mod_cast hr.2
      have hl := hR.1 l hl
      have hsq := abs_mul_abs_self x
      have habs : r ≤ |x| := not_lt.1 fun h => by nlinarith [hl.1, abs_nonneg x]
      have hstrict : (l.strict || l.value != r * r) = true → r < |x| := by
        intro hs
        refine lt_of_le_of_ne habs fun h => ?_
        rw [← h] at hsq
        rcases Bool.or_eq_true_iff.1 hs with hs | hs
        · linarith [hl.2 hs]
        · have : r * r < l.value := lt_of_le_of_ne hr.2 (Ne.symm (by simpa using hs))
          have : (r : ℝ) * r < l.value := by exact_mod_cast this
          linarith [hl.1]
      split
      · next h =>
        obtain ⟨k, hk, h⟩ := (Option.any_eq_true _ _).1 h
        have h0 : (0 : ℝ) ≤ x :=
          le_trans (by exact_mod_cast of_decide_eq_true h) (hx.1 k hk).1
        rw [abs_of_nonneg h0] at habs hstrict
        exact mem_inter outer (mem_lower ⟨habs, hstrict⟩)
      · split
        · next h =>
          obtain ⟨k, hk, h⟩ := (Option.any_eq_true _ _).1 h
          have h0 : x ≤ 0 :=
            le_trans (hx.2 k hk).1 (by exact_mod_cast of_decide_eq_true h)
          rw [abs_of_nonpos h0] at habs hstrict
          refine mem_inter outer (mem_upper ⟨?_, fun hs => ?_⟩)
          · simpa [Limit.scale] using le_neg_of_le_neg habs
          · simpa [Limit.scale] using lt_neg_of_lt_neg (hstrict (by simpa [Limit.scale] using hs))
        · exact outer
    · exact outer
  · exact outer

theorem mem_ofItv {n : Int} {I : Itv} (h : n ∈ I) : (n : ℝ) ∈ ofItv I := by
  refine ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hl
    have : m ≤ n := h.1 m hm
    exact ⟨by simpa using this, by simp⟩
  · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hu
    have : n ≤ m := h.2 m hm
    exact ⟨by simpa using this, by simp⟩

theorem least_le {l : Limit} {n : Int} (h : l.Below n) : least l ≤ n := by
  unfold least
  split
  · next hs =>
    have h : l.value < n := by exact_mod_cast h.2 hs
    exact Int.add_one_le_iff.2 (Rat.floor_lt_iff.2 h)
  · have h : l.value ≤ n := by exact_mod_cast h.1
    have : -n ≤ (-l.value).floor := Rat.le_floor_iff.2 (by push_cast; exact neg_le_neg h)
    omega

theorem le_greatest {u : Limit} {n : Int} (h : u.Above n) : n ≤ greatest u := by
  unfold greatest
  split
  · next hs =>
    have h : (n : Rat) < u.value := by exact_mod_cast h.2 hs
    have : (-u.value).floor < -n := Rat.floor_lt_iff.2 (by push_cast; exact neg_lt_neg h)
    omega
  · exact Rat.le_floor_iff.2 (by exact_mod_cast h.1)

theorem mem_integers {n : Int} (h : (n : ℝ) ∈ S) : n ∈ S.integers := by
  refine ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hl
    exact least_le (h.1 m hm)
  · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact le_greatest (h.2 m hm)

theorem mem_floors (h : x ∈ S) : ⌊x⌋ ∈ S.floors := by
  refine ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hl
    refine Int.le_floor.2 (le_trans ?_ (h.1 m hm).1)
    exact_mod_cast Rat.floor_le m.value
  · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hu
    have hx := Int.floor_le x
    exact le_greatest ⟨hx.trans (h.2 m hm).1, fun hs => hx.trans_lt ((h.2 m hm).2 hs)⟩

theorem le_of_atMost (h : S.atMost T = true) (hx : x ∈ S) (hy : y ∈ T) : x ≤ y := by
  unfold atMost at h
  split at h
  · next u l hu hl =>
    have : (u.value : ℝ) ≤ l.value := by exact_mod_cast of_decide_eq_true h
    exact (hx.2 _ hu).1.trans (this.trans (hy.1 _ hl).1)
  · simp at h

theorem lt_of_lessThan (h : S.lessThan T = true) (hx : x ∈ S) (hy : y ∈ T) : x < y := by
  simp only [lessThan, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨h, l, hl⟩, u, hu⟩ := h
  rw [hl, hu] at h
  exact lt_of_isEmpty h (hy.1 _ hl) (hx.2 _ hu)

theorem of_within {l : Limit} {upper : Bool} (h : S.within l upper = true) (hx : x ∈ S) :
    if upper then l.Above x else l.Below x := by
  unfold within at h
  split
  · next hu =>
    simp only [hu, ↓reduceIte, Option.any_eq_true] at h
    obtain ⟨a, ha, h⟩ := h
    exact Limit.above_of h (hx.2 a ha)
  · next hu =>
    simp only [hu, Bool.false_eq_true, ↓reduceIte, Option.any_eq_true] at h
    obtain ⟨a, ha, h⟩ := h
    exact Limit.below_of h (hx.1 a ha)

end Span

end Eremos
