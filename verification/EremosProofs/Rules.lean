import Eremos.Rules
import EremosProofs.Dom
import EremosProofs.Semantics

/-!
# The rules are sound

What a node implies about domains is true of the values in them (`implied_sound`),
for every operator that has a rule. The proof uses only `Op.Spec`.
-/

namespace Eremos

open Smtm Itv

theorem forall_mem_given {α : Type u} {c : Bool} {l : List α} {P : α → Prop} :
    (∀ z ∈ given c l, P z) ↔ (c = true → ∀ z ∈ l, P z) := by
  cases c <;> simp [given]

/-! ## Intervals

`f` gives the numbers that the terms stand for. -/

section num

variable {get : Nat → Itv} {f : Nat → Int} (hf : ∀ j, f j ∈ get j) {i a b : Nat}
include hf

theorem not_sound {x : Bool} (ha : f a = bit x) (hi : f i = bit !x) :
    ∀ z ∈ impliedNum get i .not [a], f z.1 ∈ z.2 := by
  have h1 : f i = 1 - f a := by cases x <;> simp_all
  have h2 : f a = 1 - f i := by omega
  simp only [impliedNum, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨h1 ▸ mem_sub (mem_point.2 rfl) (hf a), h2 ▸ mem_sub (mem_point.2 rfl) (hf i)⟩

theorem and_sound {x y : Bool} (ha : f a = bit x) (hb : f b = bit y) (hi : f i = bit (x && y)) :
    ∀ z ∈ impliedNum get i .and [a, b], f z.1 ∈ z.2 := by
  have hr := hf i; have hx := hf a; have hy := hf b
  simp only [impliedNum, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Bool.or_eq_true, mem_point]
  refine ⟨⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
  · have := one_le_of_isTrue hr h
    cases x <;> cases y <;> simp_all
  · rcases h with h | h
    · have := le_zero_of_isFalse hx h
      cases x <;> cases y <;> simp_all
    · have := le_zero_of_isFalse hy h
      cases x <;> cases y <;> simp_all
  · have := one_le_of_isTrue hx h
    cases x <;> cases y <;> simp_all
  · have := one_le_of_isTrue hy h
    cases x <;> cases y <;> simp_all

theorem or_sound {x y : Bool} (ha : f a = bit x) (hb : f b = bit y) (hi : f i = bit (x || y)) :
    ∀ z ∈ impliedNum get i .or [a, b], f z.1 ∈ z.2 := by
  have hr := hf i; have hx := hf a; have hy := hf b
  simp only [impliedNum, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Bool.or_eq_true, mem_point]
  refine ⟨⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
  · have := le_zero_of_isFalse hr h
    cases x <;> cases y <;> simp_all
  · rcases h with h | h
    · have := one_le_of_isTrue hx h
      cases x <;> cases y <;> simp_all
    · have := one_le_of_isTrue hy h
      cases x <;> cases y <;> simp_all
  · have := le_zero_of_isFalse hx h
    cases x <;> cases y <;> simp_all
  · have := le_zero_of_isFalse hy h
    cases x <;> cases y <;> simp_all

theorem add_sound (hi : f i = f a + f b) :
    ∀ z ∈ impliedNum get i .add [a, b], f z.1 ∈ z.2 := by
  have h1 : f a = f i - f b := by omega
  have h2 : f b = f i - f a := by omega
  simp only [impliedNum, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hi ▸ mem_add (hf a) (hf b), h1 ▸ mem_sub (hf i) (hf b), h2 ▸ mem_sub (hf i) (hf a)⟩

theorem mul_sound (hi : f i = f a * f b) :
    ∀ z ∈ impliedNum get i .mul [a, b], f z.1 ∈ z.2 := by
  have hr := hf i; have ha := hf a; have hb := hf b
  simp only [impliedNum, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq, beq_iff_eq]
  refine ⟨⟨⟨hi ▸ mem_mul ha hb, ?_⟩, ?_⟩, ?_⟩
  · rintro rfl
    exact mem_atLeast.2 (hi ▸ mul_self_nonneg _)
  · split
    · next k h =>
      simp only [forall_mem_given, List.mem_cons, List.not_mem_nil, or_false, forall_eq, bne_iff_ne]
      exact fun hk => mem_unscale hk (by rw [← eq_of_point? ha h, ← hi]; exact hr)
    · simp
  · split
    · next k h =>
      simp only [forall_mem_given, List.mem_cons, List.not_mem_nil, or_false, forall_eq, bne_iff_ne]
      exact fun hk => mem_unscale hk (by rw [← eq_of_point? hb h, mul_comm, ← hi]; exact hr)
    · simp

theorem le_sound (hi : f i = bit (decide (f a ≤ f b))) :
    ∀ z ∈ impliedNum get i .le [a, b], f z.1 ∈ z.2 := by
  have hr := hf i; have ha := hf a; have hb := hf b
  simp only [impliedNum, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, mem_mk, mem_point,
    Option.map_eq_some_iff]
  refine ⟨⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
  · have := one_le_of_isTrue hr h
    have hab : f a ≤ f b := by by_contra hn; simp [hn] at hi; omega
    exact ⟨⟨by simp, fun u hu => hab.trans (hb.2 u hu)⟩, fun l hl => (ha.1 l hl).trans hab, by simp⟩
  · have := le_zero_of_isFalse hr h
    have hab : f b < f a := by by_contra hn; simp [not_lt.1 hn] at hi; omega
    refine ⟨⟨?_, by simp⟩, by simp, ?_⟩
    · rintro _ ⟨l, hl, rfl⟩
      have := hb.1 l hl; omega
    · rintro _ ⟨u, hu, rfl⟩
      have := ha.2 u hu; omega
  · have := le_zero_of_isFalse (mem_sub ha hb) h
    have hab : f a ≤ f b := by omega
    simp [hi, hab]
  · have := one_le_of_isTrue (mem_sub ha hb) h
    have hab : ¬ f a ≤ f b := by omega
    simp [hi, hab]

omit hf in
theorem mod_mem (n : Int) {k : Int} (hk : k ≠ 0) :
    n % k ∈ (⟨some 0, some (k.natAbs - 1)⟩ : Itv) := by
  have := Int.emod_nonneg n hk
  have := Int.emod_lt n hk
  simp only [mem_mk, Option.some.injEq, forall_eq']
  omega

theorem div_sound {k : Int} (hk : k ≠ 0) (hi : f i = f a / k) :
    ∀ z ∈ impliedNum get i (.div k) [a], f z.1 ∈ z.2 := by
  simp only [impliedNum, forall_mem_given, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  refine fun _ => ⟨hi ▸ mem_div hk (hf a), ?_⟩
  have h := mem_add (mem_scale (k := k) (hf i)) (mod_mem (f a) hk)
  rwa [hi, Int.mul_ediv_add_emod] at h

theorem mod_sound {k : Int} (hk : k ≠ 0) (hi : f i = f a % k) :
    ∀ z ∈ impliedNum get i (.mod k) [a], f z.1 ∈ z.2 := by
  simp only [impliedNum, forall_mem_given, List.forall_mem_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq]
  refine fun _ => ⟨hi ▸ mod_mem _ hk, ?_⟩
  split
  · next n h => simp [hi, eq_of_point? (hf a) h, mem_point]
  · simp

end num

/-- The rules for numbers speak only of the node and its arguments. -/
theorem impliedNum_term {get : Nat → Itv} {i : Nat} {op : Op} {args : List Nat} :
    ∀ z ∈ impliedNum get i op args, z.1 = i ∨ z.1 ∈ args := by
  intro z hz
  unfold impliedNum at hz
  split at hz <;> grind [given]

/-! ## Domains -/

theorem map_eq_one {α : Type u} {β : Type v} {f : α → β} {l : List α} {x : β}
    (h : l.map f = [x]) : ∃ a, l = [a] ∧ f a = x := by
  rcases l with _ | ⟨a, _ | _⟩ <;> simp_all

theorem map_eq_two {α : Type u} {β : Type v} {f : α → β} {l : List α} {x y : β}
    (h : l.map f = [x, y]) : ∃ a b, l = [a, b] ∧ f a = x ∧ f b = y := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all

theorem map_eq_three {α : Type u} {β : Type v} {f : α → β} {l : List α} {x y z : β}
    (h : l.map f = [x, y, z]) : ∃ a b c, l = [a, b, c] ∧ f a = x ∧ f b = y ∧ f c = z := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp_all

section dom

variable {get : Nat → Dom} {v : Nat → SmtValue} (hv : ∀ j, v j ∈ get j) {i : Nat}
include hv

/-- To use a rule for numbers, show that the node and its arguments stand for
numbers, and that the rule is sound for these. -/
theorem implied_of_num {op : Op} {args : List Nat} (hop : implied get i ⟨op, args⟩ =
      (impliedNum (fun j => (get j).itv) i op args).map fun (j, I) => (j, .num I))
    (hnum : ∀ j ∈ i :: args, (num? (v j)).isSome)
    (h : ∀ f : Nat → Int, (∀ j ∈ i :: args, num? (v j) = some (f j)) →
      (∀ j, f j ∈ (get j).itv) → ∀ z ∈ impliedNum (fun j => (get j).itv) i op args, f z.1 ∈ z.2) :
    ∀ z ∈ implied get i ⟨op, args⟩, v z.1 ∈ z.2 := by
  have hf : ∀ j ∈ i :: args, num? (v j) = some ((num? (v j)).getD 0) := by
    intro j hj
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hnum j hj)
    simp [hn]
  have hmem : ∀ j, (num? (v j)).getD 0 ∈ (get j).itv := by
    intro j
    cases hn : num? (v j) with
    | some n => exact Dom.mem_itv hn (hv j)
    | none =>
      cases hd : get j with
      | any => exact mem_top _
      | num I =>
        obtain ⟨n, hn', _⟩ := Dom.mem_num.1 (hd ▸ hv j)
        simp [hn] at hn'
  rw [hop]
  simp only [List.mem_map, forall_exists_index, and_imp]
  rintro _ z hz rfl
  have hz' : z.1 ∈ i :: args := by simpa using impliedNum_term z hz
  exact Dom.mem_num_of (hf z.1 hz') (h _ hf hmem z hz)

theorem eq_sound {a b : Nat} {c : Bool} (hc : v i = .Boolean c)
    (ht : __smtx_typeof_value (v a) = __smtx_typeof_value (v b)) (h : c = true ↔ v a = v b) :
    ∀ z ∈ implied get i ⟨.eq, [a, b]⟩, v z.1 ∈ z.2 := by
  have hr := Dom.mem_itv (by rw [hc]; rfl) (hv i)
  have ha := hv a; have hb := hv b
  have eq_of_true (h' : (get i).itv.isTrue = true) : v a = v b := by
    have := one_le_of_isTrue hr h'
    cases c <;> simp_all
  have ne_of_false (h' : (get i).itv.isFalse = true) : v a ≠ v b := by
    have := le_zero_of_isFalse hr h'
    cases c <;> simp_all
  simp only [implied, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hc, Dom.mem_bool, Bool.and_eq_true,
    beq_iff_eq]
  refine ⟨⟨⟨⟨fun h' => ?_, fun h' => ?_⟩, fun h' => ?_⟩, ?_⟩, ?_⟩
  · have := eq_of_true h'
    exact ⟨this ▸ hb, this ▸ ha⟩
  · by_contra hne
    have hab := h.1 (by simpa using hne)
    exact Dom.not_mem_of_isEmpty h' (Dom.mem_meet ha (hab ▸ hb))
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h'.1
    exact h.2 (eq_of_num? (Dom.num?_of_point? ha hn) (Dom.num?_of_point? hb (h'.2 ▸ hn)) ht)
  · split
    · next k hk =>
      simp only [forall_mem_given, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact fun h' => Dom.mem_without hb fun hn =>
        ne_of_false h' (eq_of_num? (Dom.num?_of_point? ha hk) hn ht)
    · simp
  · split
    · next k hk =>
      simp only [forall_mem_given, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact fun h' => Dom.mem_without ha fun hn =>
        ne_of_false h' (eq_of_num? hn (Dom.num?_of_point? hb hk) ht)
    · simp

theorem ite_sound {c a b : Nat} {t : Bool} (hc : v c = .Boolean t)
    (h : v i = if t then v a else v b) :
    ∀ z ∈ implied get i ⟨.ite, [c, a, b]⟩, v z.1 ∈ z.2 := by
  have ht := Dom.mem_itv (by rw [hc]; rfl) (hv c)
  have hr := hv i; have ha := hv a; have hb := hv b
  simp only [implied, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hc, Dom.mem_bool]
  refine ⟨⟨⟨⟨fun h' => ?_, fun h' => ?_⟩, fun h' => ?_⟩, fun h' => ?_⟩, ?_⟩
  · have := one_le_of_isTrue ht h'
    cases t <;> simp_all
  · have := le_zero_of_isFalse ht h'
    cases t <;> simp_all
  · have := fun hx => Dom.not_mem_of_isEmpty h' (Dom.mem_meet hr hx)
    cases t <;> simp_all
  · have := fun hx => Dom.not_mem_of_isEmpty h' (Dom.mem_meet hr hx)
    cases t <;> simp_all
  · exact Dom.mem_join (by cases t <;> simp_all)

/-- What a node implies about domains is true of the values in them. -/
theorem implied_sound {n : Node} (h : n.op.Spec (n.args.map v) (v i)) :
    ∀ z ∈ implied get i n, v z.1 ∈ z.2 := by
  obtain ⟨op, args⟩ := n
  simp only at h
  generalize hargs : args.map v = us at h
  generalize hi : v i = w at h
  cases h with
  | const => simp [implied, impliedNum]
  | bool =>
    obtain rfl := List.map_eq_nil_iff.1 hargs
    refine implied_of_num hv rfl (by simp [hi]) fun f hf _ => ?_
    have := hf i (by simp)
    simp_all [impliedNum, mem_point, bit]
  | int =>
    obtain rfl := List.map_eq_nil_iff.1 hargs
    refine implied_of_num hv rfl (by simp [hi]) fun f hf _ => ?_
    have := hf i (by simp)
    simp_all [impliedNum, mem_point]
  | not =>
    obtain ⟨a, rfl, ha⟩ := map_eq_one hargs
    refine implied_of_num hv rfl (by simp [hi, ha]) fun f hf hm => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha,
      num?_boolean, Option.some.injEq] at hf
    exact not_sound hm hf.2.symm hf.1.symm
  | eq ht hb =>
    obtain ⟨a, b, rfl, rfl, rfl⟩ := map_eq_two hargs
    exact eq_sound hv hi ht hb
  | ite ht =>
    obtain ⟨c, a, b, rfl, hc, rfl, rfl⟩ := map_eq_three hargs
    exact ite_sound hv hc hi
  | div hk =>
    obtain ⟨a, rfl, ha⟩ := map_eq_one hargs
    refine implied_of_num hv rfl (by simp [hi, ha]) fun f hf hm => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha,
      num?_numeral, Option.some.injEq] at hf
    exact div_sound hm hk (by rw [← hf.1, ← hf.2])
  | mod hk =>
    obtain ⟨a, rfl, ha⟩ := map_eq_one hargs
    refine implied_of_num hv rfl (by simp [hi, ha]) fun f hf hm => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha,
      num?_numeral, Option.some.injEq] at hf
    exact mod_sound hm hk (by rw [← hf.1, ← hf.2])
  | _ =>
    obtain ⟨a, b, rfl, ha, hb⟩ := map_eq_two hargs
    refine implied_of_num hv rfl (by simp [hi, ha, hb]) fun f hf hm => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha, hb,
      num?_boolean, num?_numeral, Option.some.injEq] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    first
      | exact and_sound hm h2.symm h3.symm h1.symm
      | exact or_sound hm h2.symm h3.symm h1.symm
      | exact add_sound hm (by rw [← h1, ← h2, ← h3])
      | exact mul_sound hm (by rw [← h1, ← h2, ← h3])
      | exact le_sound hm (by rw [← h1, ← h2, ← h3])

end dom

end Eremos
