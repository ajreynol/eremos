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
  refine ⟨by push_cast [add]; exact add_le_add ha.1 hb.1, fun h => ?_⟩
  simp only [add, Bool.or_eq_true] at h
  push_cast [add]
  rcases h with h | h
  · linarith [ha.2 h, hb.1]
  · linarith [ha.1, hb.2 h]

theorem above_add (ha : a.Above x) (hb : b.Above y) : (a.add b).Above (x + y) := by
  refine ⟨by push_cast [add]; exact add_le_add ha.1 hb.1, fun h => ?_⟩
  simp only [add, Bool.or_eq_true] at h
  push_cast [add]
  rcases h with h | h
  · linarith [ha.2 h, hb.1]
  · linarith [ha.1, hb.2 h]

variable {k : Rat}

theorem below_scale (hk : 0 < k) (ha : a.Below x) : (a.scale k).Below (k * x) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast hk
  exact ⟨by push_cast [scale]; exact mul_le_mul_of_nonneg_left ha.1 hk.le,
    fun h => by push_cast [scale]; exact mul_lt_mul_of_pos_left (ha.2 h) hk⟩

theorem above_scale (hk : 0 < k) (ha : a.Above x) : (a.scale k).Above (k * x) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast hk
  exact ⟨by push_cast [scale]; exact mul_le_mul_of_nonneg_left ha.1 hk.le,
    fun h => by push_cast [scale]; exact mul_lt_mul_of_pos_left (ha.2 h) hk⟩

theorem below_scale_neg (hk : k < 0) (ha : a.Above x) : (a.scale k).Below (k * x) := by
  have hk : (k : ℝ) < 0 := by exact_mod_cast hk
  exact ⟨by push_cast [scale]; exact mul_le_mul_of_nonpos_left ha.1 hk.le,
    fun h => by push_cast [scale]; exact mul_lt_mul_of_neg_left (ha.2 h) hk⟩

theorem above_scale_neg (hk : k < 0) (ha : a.Below x) : (a.scale k).Above (k * x) := by
  have hk : (k : ℝ) < 0 := by exact_mod_cast hk
  exact ⟨by push_cast [scale]; exact mul_le_mul_of_nonpos_left ha.1 hk.le,
    fun h => by push_cast [scale]; exact mul_lt_mul_of_neg_left (ha.2 h) hk⟩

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

theorem mem_mul (hx : x ∈ S) (hy : y ∈ T) : x * y ∈ S.mul T := by
  unfold mul
  split
  · next h => rw [eq_of_point? hx h]; exact mem_scale hy
  · next h _ => rw [eq_of_point? hy h, mul_comm]; exact mem_scale hx
  · exact mem_top _

theorem mem_without {q : Rat} (hx : x ∈ S) (h : x ≠ q) : x ∈ S.without q := by
  unfold without
  split
  · next hl => exact mem_lower ⟨(hx.1 _ hl).1, fun _ => lt_of_le_of_ne (hx.1 _ hl).1 h.symm⟩
  · split
    · next hu => exact mem_upper ⟨(hx.2 _ hu).1, fun _ => lt_of_le_of_ne (hx.2 _ hu).1 h⟩
    · exact mem_top x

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
