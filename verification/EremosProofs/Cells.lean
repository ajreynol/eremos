import Eremos.Cells
import EremosProofs.Itv
import EremosProofs.Problem

/-!
# The cell engine is sound

An assignment lies in a cell if the value of every term lies in its interval
(`Cell.Has`). Shrinking a cell loses no assignment, because what a node implies is
true (`implied_sound`), and the halves of a cell cover it. So if every cell is
refuted, the first one was empty.
-/

namespace Eremos

/-- The number that stands for a value: Booleans are `0` and `1`. -/
def Val.num : Val → Int
  | .bool b => if b then 1 else 0
  | .int n => n

namespace Cells

open Itv

/-- The cell contains the values `f`. -/
def Cell.Has (c : Cell) (f : Nat → Int) : Prop :=
  c.empty = false ∧ ∀ i, f i ∈ c.get i

theorem Cell.Has.meet {c : Cell} {f : Nat → Int} (h : c.Has f) {i : Nat} {I : Itv}
    (hi : f i ∈ I) : (c.meet i I).Has f := by
  have hnew : f i ∈ (c.get i).inter I := mem_inter.2 ⟨h.2 i, hi⟩
  unfold Cell.meet
  dsimp only
  split
  · exact h
  · refine ⟨?_, fun j => ?_⟩
    · have : ((c.get i).inter I).isEmpty = false := by
        by_contra he
        exact not_mem_of_isEmpty (by simpa using he) hnew
      simp [h.1, this]
    · have hj := h.2 j
      simp only [Cell.get, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at hj hnew ⊢
      split
      · next hij =>
        subst hij
        split
        · exact hnew
        · exact mem_default _
      · exact hj

theorem Cell.Has.foldl_meet {f : Nat → Int} (l : List (Nat × Itv)) :
    ∀ {c : Cell}, c.Has f → (∀ x ∈ l, f x.1 ∈ x.2) →
      (l.foldl (fun c (x : Nat × Itv) => c.meet x.1 x.2) c).Has f := by
  induction l with
  | nil => exact fun h _ => h
  | cons x l ih =>
    intro c h hl
    exact ih (h.meet (hl x (by simp))) fun y hy => hl y (by simp [hy])

/-! ## What a node implies -/

section implied

variable {get : Nat → Itv} {f : Nat → Int} (hf : ∀ i, f i ∈ get i)
include hf

theorem and_sound {i a b : Nat} {x y : Bool} (ha : f a = if x then 1 else 0)
    (hb : f b = if y then 1 else 0) (hi : f i = if x && y then 1 else 0) :
    ∀ z ∈ implied get i (.and a b), f z.1 ∈ z.2 := by
  have := hf i; have := hf a; have := hf b
  unfold implied
  dsimp only
  split
  · next h =>
    have := one_le_of_isTrue (hf i) h
    cases x <;> cases y <;> simp_all [mem_point]
  · split
    · next h =>
      rcases Bool.or_eq_true_iff.1 h with h | h
      · have := le_zero_of_isFalse (hf a) h
        cases x <;> cases y <;> simp_all [mem_point]
      · have := le_zero_of_isFalse (hf b) h
        cases x <;> cases y <;> simp_all [mem_point]
    · split
      · next h =>
        have := one_le_of_isTrue (hf a) h
        cases x <;> cases y <;> simp_all
      · split
        · next h =>
          have := one_le_of_isTrue (hf b) h
          cases x <;> cases y <;> simp_all
        · simp

theorem or_sound {i a b : Nat} {x y : Bool} (ha : f a = if x then 1 else 0)
    (hb : f b = if y then 1 else 0) (hi : f i = if x || y then 1 else 0) :
    ∀ z ∈ implied get i (.or a b), f z.1 ∈ z.2 := by
  have := hf i; have := hf a; have := hf b
  unfold implied
  dsimp only
  split
  · next h =>
    have := le_zero_of_isFalse (hf i) h
    cases x <;> cases y <;> simp_all [mem_point]
  · split
    · next h =>
      rcases Bool.or_eq_true_iff.1 h with h | h
      · have := one_le_of_isTrue (hf a) h
        cases x <;> cases y <;> simp_all [mem_point]
      · have := one_le_of_isTrue (hf b) h
        cases x <;> cases y <;> simp_all [mem_point]
    · split
      · next h =>
        have := le_zero_of_isFalse (hf a) h
        cases x <;> cases y <;> simp_all
      · split
        · next h =>
          have := le_zero_of_isFalse (hf b) h
          cases x <;> cases y <;> simp_all
        · simp

theorem eq_sound {i a b : Nat} (hi : f i = if f a = f b then 1 else 0) :
    ∀ z ∈ implied get i (.eq a b), f z.1 ∈ z.2 := by
  have ha := hf a; have hb := hf b
  unfold implied
  dsimp only
  split
  · next h =>
    have h1 := one_le_of_isTrue (hf i) h
    have hab : f a = f b := by by_contra hne; simp [hne] at hi; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hab ▸ hb, hab ▸ ha⟩
  · split
    · next h =>
      have hab : f a ≠ f b := fun hab => not_mem_of_isEmpty h (mem_inter.2 ⟨ha, hab ▸ hb⟩)
      simp [hi, hab, mem_point]
    · next hne =>
      have ne_of_false (h : (get i).isFalse = true) : f a ≠ f b := by
        have := le_zero_of_isFalse (hf i) h
        intro hab; simp [hab] at hi; omega
      split
      · next h h' =>
        have := eq_of_overlap h h' (by simpa using hne)
        have := eq_of_point? ha h
        have := eq_of_point? hb h'
        have hab : f a = f b := by omega
        simp [hi, hab, mem_point]
      · next n h _ =>
        split
        · next h' =>
          have := ne_of_false h'
          have := eq_of_point? ha h
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
          exact mem_without hb (by omega)
        · simp
      · next n _ h =>
        split
        · next h' =>
          have := ne_of_false h'
          have := eq_of_point? hb h
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
          exact mem_without ha (by omega)
        · simp
      · simp

theorem ite_sound {i c a b : Nat} {t : Bool} (hc : f c = if t then 1 else 0)
    (hi : f i = if t then f a else f b) : ∀ z ∈ implied get i (.ite c a b), f z.1 ∈ z.2 := by
  have hr := hf i; have ha := hf a; have hb := hf b; have ht := hf c
  unfold implied
  dsimp only
  split
  · next h =>
    have := one_le_of_isTrue ht h
    cases t <;> simp_all
  · split
    · next h =>
      have := le_zero_of_isFalse ht h
      cases t <;> simp_all
    · split
      · next h =>
        have := fun hr hx => not_mem_of_isEmpty (n := f i) h (mem_inter.2 ⟨hr, hx⟩)
        cases t <;> simp_all [mem_point]
      · split
        · next h =>
          have := fun hr hx => not_mem_of_isEmpty (n := f i) h (mem_inter.2 ⟨hr, hx⟩)
          cases t <;> simp_all [mem_point]
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
          exact mem_hull (by cases t <;> simp_all)

theorem mul_sound {i a b : Nat} (hi : f i = f a * f b) :
    ∀ z ∈ implied get i (.mul a b), f z.1 ∈ z.2 := by
  have hr := hf i; have ha := hf a; have hb := hf b
  unfold implied
  dsimp only
  simp only [List.mem_cons, forall_eq_or_imp]
  constructor
  · rw [hi]
    split
    · next hab =>
      subst hab
      exact mem_inter.2 ⟨mem_mul ha hb, mem_atLeast.2 (mul_self_nonneg _)⟩
    · exact mem_mul ha hb
  · split
    · next k h =>
      split
      · simp
      · next hk =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        exact mem_unscale hk (by rw [← eq_of_point? ha h, ← hi]; exact hr)
    · next k h _ =>
      split
      · simp
      · next hk =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        exact mem_unscale hk (by rw [← eq_of_point? hb h, mul_comm, ← hi]; exact hr)
    · simp

theorem le_sound {i a b : Nat} (hi : f i = if f a ≤ f b then 1 else 0) :
    ∀ z ∈ implied get i (.le a b), f z.1 ∈ z.2 := by
  have hr := hf i; have ha := hf a; have hb := hf b
  unfold implied
  dsimp only
  split
  · next h =>
    have := one_le_of_isTrue hr h
    have hab : f a ≤ f b := by by_contra hn; simp [hn] at hi; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, mem_mk]
    exact ⟨⟨by simp, fun u hu => hab.trans (hb.2 u hu)⟩, fun l hl => (ha.1 l hl).trans hab, by simp⟩
  · split
    · next h =>
      have := le_zero_of_isFalse hr h
      have hab : f b < f a := by by_contra hn; simp [not_lt.1 hn] at hi; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, mem_mk,
        Option.map_eq_some_iff]
      refine ⟨⟨?_, by simp⟩, by simp, ?_⟩
      · rintro _ ⟨l, hl, rfl⟩
        have := hb.1 l hl; omega
      · rintro _ ⟨u, hu, rfl⟩
        have := ha.2 u hu; omega
    · split
      · next h =>
        have := le_zero_of_isFalse (mem_sub ha hb) h
        have hab : f a ≤ f b := by omega
        simp [hi, hab, mem_point]
      · split
        · next h =>
          have := one_le_of_isTrue (mem_sub ha hb) h
          have hab : ¬ f a ≤ f b := by omega
          simp [hi, hab, mem_point]
        · simp

omit hf in
theorem mod_mem (n : Int) {k : Int} (hk : k ≠ 0) :
    n % k ∈ (⟨some 0, some (k.natAbs - 1)⟩ : Itv) := by
  have := Int.emod_nonneg n hk
  have := Int.emod_lt n hk
  simp only [mem_mk, Option.some.injEq, forall_eq']
  omega

theorem div_sound {i a : Nat} {k : Int} (hk : k ≠ 0) (hi : f i = f a / k) :
    ∀ z ∈ implied get i (.div a k), f z.1 ∈ z.2 := by
  simp only [implied, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨hi ▸ mem_div hk (hf a), ?_⟩
  have h := mem_add (mem_scale (k := k) (hf i)) (mod_mem (f a) hk)
  rwa [hi, Int.mul_ediv_add_emod] at h

theorem mod_sound {i a : Nat} {k : Int} (hk : k ≠ 0) (hi : f i = f a % k) :
    ∀ z ∈ implied get i (.mod a k), f z.1 ∈ z.2 := by
  unfold implied
  dsimp only
  split
  · next n h => simp [hi, eq_of_point? (hf a) h, mem_point]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact hi ▸ mod_mem _ hk

end implied

/-- The numbers that stand for the values of a problem's nodes. -/
def nums (p : Problem) (ρ : Assignment) (i : Nat) : Int := (p.value ρ i).num

variable {p : Problem} (hp : p.wellFormed = true) (ρ : Assignment)
include hp

/-- What a node implies about the intervals is true of the values in them. -/
theorem implied_sound {get : Nat → Itv} (hf : ∀ i, nums p ρ i ∈ get i) {i : Nat}
    (hi : i < p.nodes.size) : ∀ z ∈ implied get i p.nodes[i], nums p ρ z.1 ∈ z.2 := by
  have hsort := p.isSome_sortOf hp hi
  rw [p.sortOf_eq hp hi] at hsort
  have hval : nums p ρ i = (p.nodes[i].value ρ (p.value ρ)).num := by
    rw [nums, p.value_eq hp ρ hi]
  have hbool : ∀ a, p.sortOf a = some .bool → ∃ b, p.value ρ a = .bool b := by
    intro a h
    have := p.srt_value ρ h
    cases hv : p.value ρ a <;> simp_all [Val.srt]
  have hint : ∀ a, p.sortOf a = some .int → ∃ n, p.value ρ a = .int n := by
    intro a h
    have := p.srt_value ρ h
    cases hv : p.value ρ a <;> simp_all [Val.srt]
  generalize p.nodes[i] = n at *
  cases n with
  | const s x => simp [implied]
  | bool b => simp [implied, hval, Node.value, Val.num, mem_point]
  | int n => simp [implied, hval, Node.value, Val.num, mem_point]
  | not a =>
    simp only [Node.sort, Option.isSome_ite] at hsort
    obtain ⟨x, hx⟩ := hbool a hsort
    have h1 : nums p ρ i = 1 - nums p ρ a := by
      cases x <;> (rw [hval]; simp [nums, Node.value, hx, Val.asBool, Val.num])
    have h2 : nums p ρ a = 1 - nums p ρ i := by omega
    simp only [implied, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h1 ▸ mem_sub (mem_point.2 rfl) (hf a), h2 ▸ mem_sub (mem_point.2 rfl) (hf i)⟩
  | and a b =>
    simp only [Node.sort, Option.isSome_ite] at hsort
    obtain ⟨x, hx⟩ := hbool a hsort.1
    obtain ⟨y, hy⟩ := hbool b hsort.2
    exact and_sound hf (x := x) (y := y) (by simp [nums, hx, Val.num]) (by simp [nums, hy, Val.num])
      (by simp [hval, Node.value, hx, hy, Val.asBool, Val.num])
  | or a b =>
    simp only [Node.sort, Option.isSome_ite] at hsort
    obtain ⟨x, hx⟩ := hbool a hsort.1
    obtain ⟨y, hy⟩ := hbool b hsort.2
    exact or_sound hf (x := x) (y := y) (by simp [nums, hx, Val.num]) (by simp [nums, hy, Val.num])
      (by simp [hval, Node.value, hx, hy, Val.asBool, Val.num])
  | eq a b =>
    simp only [Node.sort, Option.isSome_ite] at hsort
    refine eq_sound hf ?_
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hsort.2
    cases s with
    | bool =>
      obtain ⟨x, hx⟩ := hbool a hs
      obtain ⟨y, hy⟩ := hbool b (hsort.1 ▸ hs)
      cases x <;> cases y <;> (rw [hval]; simp [nums, Node.value, hx, hy, Val.num])
    | int =>
      obtain ⟨x, hx⟩ := hint a hs
      obtain ⟨y, hy⟩ := hint b (hsort.1 ▸ hs)
      rw [hval]
      simp [nums, Node.value, hx, hy, Val.num]
  | ite c a b =>
    simp only [Node.sort] at hsort
    split at hsort
    · next h =>
      obtain ⟨t, ht⟩ := hbool c h.1
      exact ite_sound hf (t := t) (by simp [nums, ht, Val.num])
        (by cases t <;> (rw [hval]; simp [nums, Node.value, ht, Val.asBool]))
    · simp at hsort
  | add a b =>
    simp only [Node.sort, Option.isSome_ite] at hsort
    obtain ⟨x, hx⟩ := hint a hsort.1
    obtain ⟨y, hy⟩ := hint b hsort.2
    have h : nums p ρ i = nums p ρ a + nums p ρ b := by
      rw [hval]; simp [nums, Node.value, hx, hy, Val.asInt, Val.num]
    have h1 : nums p ρ a = nums p ρ i - nums p ρ b := by omega
    have h2 : nums p ρ b = nums p ρ i - nums p ρ a := by omega
    simp only [implied, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h ▸ mem_add (hf a) (hf b), h1 ▸ mem_sub (hf i) (hf b), h2 ▸ mem_sub (hf i) (hf a)⟩
  | mul a b =>
    simp only [Node.sort, Option.isSome_ite] at hsort
    obtain ⟨x, hx⟩ := hint a hsort.1
    obtain ⟨y, hy⟩ := hint b hsort.2
    exact mul_sound hf (by rw [hval]; simp [nums, Node.value, hx, hy, Val.asInt, Val.num])
  | le a b =>
    simp only [Node.sort, Option.isSome_ite] at hsort
    obtain ⟨x, hx⟩ := hint a hsort.1
    obtain ⟨y, hy⟩ := hint b hsort.2
    exact le_sound hf (by rw [hval]; simp [nums, Node.value, hx, hy, Val.asInt, Val.num])
  | div a k =>
    simp only [Node.sort, Option.isSome_ite] at hsort
    obtain ⟨x, hx⟩ := hint a hsort.1
    exact div_sound hf hsort.2 (by rw [hval]; simp [nums, Node.value, hx, Val.asInt, Val.num])
  | mod a k =>
    simp only [Node.sort, Option.isSome_ite] at hsort
    obtain ⟨x, hx⟩ := hint a hsort.1
    exact mod_sound hf hsort.2 (by rw [hval]; simp [nums, Node.value, hx, Val.asInt, Val.num])

/-! ## The search -/

variable {ρ}

theorem visit_has {c : Cell} (h : c.Has (nums p ρ)) {i : Nat} (hi : i < p.nodes.size) :
    (visit p c i hi).Has (nums p ρ) := by
  unfold visit
  split
  · exact h
  · exact h.foldl_meet _ (implied_sound hp ρ h.2 hi)

theorem propagate_has (rounds : Nat) {c : Cell} (h : c.Has (nums p ρ)) :
    (propagate p rounds c).Has (nums p ρ) := by
  induction rounds generalizing c with
  | zero => exact h
  | succ rounds ih =>
    have fold_has (n : Nat) (hn : n ≤ p.nodes.size) {c : Cell} (h : c.Has (nums p ρ)) :
        (Nat.fold n (fun i h c => visit p c i (Nat.lt_of_lt_of_le h hn)) c).Has (nums p ρ) := by
      induction n with
      | zero => exact h
      | succ n ih => rw [Nat.fold_succ]; exact visit_has hp (ih (by omega)) _
    have foldRev_has (n : Nat) (hn : n ≤ p.nodes.size) {c : Cell} (h : c.Has (nums p ρ)) :
        (Nat.foldRev n (fun i h c => visit p c i (Nat.lt_of_lt_of_le h hn)) c).Has (nums p ρ) := by
      induction n generalizing c with
      | zero => exact h
      | succ n ih => rw [Nat.foldRev_succ]; exact ih (by omega) (visit_has hp h _)
    have h' := fold_has _ le_rfl (foldRev_has _ le_rfl (c := { c with changed := false }) h)
    unfold propagate
    dsimp only
    split
    · exact h'
    · exact ih h'

/-- If the search answers `unsat`, no assignment lies in the cell. -/
theorem search_sound (split : Cell → Option Split) (depth steps : Nat) (c : Cell)
    (h : (search p split depth steps c).1 = .unsat) : ¬ c.Has (nums p ρ) := by
  induction depth generalizing steps c with
  | zero => simp [search] at h
  | succ depth ih =>
    intro hc
    cases steps with
    | zero => simp [search] at h
    | succ steps =>
      have hc := propagate_has hp 8 hc
      have halves (i : Nat) (k : Int)
          (h1 : ¬ ((propagate p 8 c).meet i (.atMost k)).Has (nums p ρ))
          (h2 : ¬ ((propagate p 8 c).meet i (.atLeast (k + 1))).Has (nums p ρ)) : False := by
        rcases le_or_gt (nums p ρ i) k with hk | hk
        · exact h1 (hc.meet (mem_atMost.2 hk))
        · exact h2 (hc.meet (mem_atLeast.2 (by omega)))
      unfold search at h
      dsimp only at h
      split at h
      · next he => simp [hc.1] at he
      · split at h
        · simp at h
        · split at h
          · simp at h
          · next i k upperFirst _ =>
            cases upperFirst <;> split at h
            · simp at h
            · next h1 => exact halves i k (ih _ _ (congrArg Prod.fst h1)) (ih _ _ h)
            · split at h <;> simp at h
            · simp at h
            · next h1 => exact halves i k (ih _ _ h) (ih _ _ (congrArg Prod.fst h1))
            · split at h <;> simp at h

omit hp in
theorem initial_has (h : p.holds ρ = true) : (initial p).Has (nums p ρ) := by
  have hsorts : Cell.Has { itvs := p.sorts.map fun
      | some .bool => ⟨some 0, some 1⟩
      | _ => .top } (nums p ρ) := by
    refine ⟨rfl, fun i => ?_⟩
    simp only [Cell.get, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases hs : p.sorts[i]? with
    | none => exact mem_default _
    | some s =>
      simp only [Option.map_some, Option.getD_some]
      split
      · have := p.srt_value ρ (i := i) (s := .bool) (by simp [Problem.sortOf, hs])
        rw [nums]
        cases hv : p.value ρ i with
        | bool b => cases b <;> simp [Val.num]
        | int n => simp [hv, Val.srt] at this
      · exact mem_top _
  have hasserts := Problem.holds_iff.1 h
  unfold initial
  dsimp only
  rw [← Array.foldl_toList]
  have hasserts : ∀ a ∈ p.asserts.toList, nums p ρ a = 1 := by
    intro a ha
    have := hasserts a (Array.mem_toList_iff.1 ha)
    rw [nums]
    cases hv : p.value ρ a <;> simp_all [Val.asBool, Val.num]
  generalize p.asserts.toList = l at hasserts
  suffices key : ∀ c : Cell, c.Has (nums p ρ) →
      (l.foldl (fun c a => c.meet a (.point 1)) c).Has (nums p ρ) from key _ hsorts
  clear hsorts
  induction l with
  | nil => exact fun _ hc => hc
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hasserts
    exact fun c hc => ih hasserts.2 _ (hc.meet (mem_point.2 hasserts.1))

/-- When the engine answers `unsat`, no assignment satisfies the problem. -/
theorem engine_sound (limits : Limits) (h : engine.run p limits = .unsat) (ρ : Assignment) :
    p.holds ρ = false := by
  by_contra hρ
  exact search_sound hp _ _ _ _ h (initial_has (by simpa using hρ))

end Cells

end Eremos
