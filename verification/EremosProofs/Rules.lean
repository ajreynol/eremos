import Eremos.Rules
import EremosProofs.Semantics
import EremosProofs.WordRules

/-!
# The rules are sound

What a node implies about domains is true of the values in them (`implied_sound`),
for every operator that has a rule. The proof uses only `Op.Spec`.
-/

namespace Eremos

open Smtm Itv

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

theorem wordLt_sound (hi : f i = bit (decide (f a < f b))) :
    ∀ z ∈ impliedNum get i .wordLt [a, b], f z.1 ∈ z.2 := by
  have hr := hf i; have ha := hf a; have hb := hf b
  simp only [impliedNum, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, mem_mk, mem_point,
    Option.map_eq_some_iff]
  refine ⟨⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
  · have := one_le_of_isTrue hr h
    have hab : f a < f b := by by_contra hn; simp [hn] at hi; omega
    refine ⟨⟨by simp, ?_⟩, ?_, by simp⟩
    · rintro _ ⟨u, hu, rfl⟩
      have := hb.2 u hu; omega
    · rintro _ ⟨l, hl, rfl⟩
      have := ha.1 l hl; omega
  · have := le_zero_of_isFalse hr h
    have hab : f b ≤ f a := by by_contra hn; simp [not_le.1 hn] at hi; omega
    exact ⟨⟨fun l hl => (hb.1 l hl).trans hab, by simp⟩, by simp, fun u hu => hab.trans (ha.2 u hu)⟩
  · have := one_le_of_isTrue (mem_sub hb ha) h
    have hab : f a < f b := by omega
    simp [hi, hab]
  · have := le_zero_of_isFalse (mem_sub hb ha) h
    have hab : ¬ f a < f b := by omega
    simp [hi, hab]

theorem wordToInt_sound (hi : f i = f a) :
    ∀ z ∈ impliedNum get i .wordToInt [a], f z.1 ∈ z.2 := by
  simp only [impliedNum, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hi ▸ hf a, hi ▸ hf i⟩

omit hf in
theorem mod_mem (n : Int) {k : Int} (hk : k ≠ 0) :
    n % k ∈ (⟨some 0, some (k.natAbs - 1)⟩ : Itv) := by
  have := Int.emod_nonneg n hk
  have := Int.emod_lt n hk
  simp only [mem_mk, Option.some.injEq, forall_eq']
  omega

theorem impliedDiv_sound {k : Int} (hi : k ≠ 0 → f i = f a / k) :
    ∀ z ∈ impliedDiv get i a k, f z.1 ∈ z.2 := by
  simp only [impliedDiv, forall_mem_given, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, bne_iff_ne]
  intro hk
  refine ⟨hi hk ▸ mem_div hk (hf a), ?_⟩
  have h := mem_add (mem_scale (k := k) (hf i)) (mod_mem (f a) hk)
  rwa [hi hk, Int.mul_ediv_add_emod] at h

theorem impliedMod_sound {k : Int} (hi : k ≠ 0 → f i = f a % k) :
    ∀ z ∈ impliedMod get i a k, f z.1 ∈ z.2 := by
  simp only [impliedMod, forall_mem_given, List.forall_mem_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq, bne_iff_ne]
  intro hk
  refine ⟨hi hk ▸ mod_mem _ hk, ?_⟩
  split
  · next n h => simp [hi hk, eq_of_point? (hf a) h, mem_point]
  · simp

theorem quotient_sound (hi : f b ≠ 0 → f i = f a / f b) :
    ∀ z ∈ impliedNum get i .quotient [a, b], f z.1 ∈ z.2 := by
  simp only [impliedNum, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq]
  constructor
  · split
    · next k h => exact impliedDiv_sound hf (eq_of_point? (hf b) h ▸ hi)
    · simp
  · rintro ⟨hb, l, hl, h0⟩
    have hb := one_le_of_isTrue (hf b) hb
    have ha : 0 ≤ f a := h0.trans ((hf a).1 l hl)
    rw [hi (by omega)]
    exact mem_mk.2 ⟨by simpa using Int.ediv_nonneg ha (by omega),
      fun h hh => (Int.ediv_le_self _ ha).trans ((hf a).2 h hh)⟩

theorem remainder_sound (hi : f b ≠ 0 → f i = f a % f b) :
    ∀ z ∈ impliedNum get i .remainder [a, b], f z.1 ∈ z.2 := by
  simp only [impliedNum, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, fun hb => ?_⟩, ?_⟩
  · split
    · next k h => exact impliedMod_sound hf (eq_of_point? (hf b) h ▸ hi)
    · simp
  · have hb := one_le_of_isTrue (hf b) hb
    rw [hi (by omega)]
    refine mem_mk.2 ⟨by simpa using Int.emod_nonneg _ (by omega), fun h hh => ?_⟩
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hh
    have := Int.emod_lt_of_pos (f a) (by omega : 0 < f b)
    have := (hf b).2 m hm
    omega
  · rintro ⟨hb, l, hl, h0⟩
    have hb := one_le_of_isTrue (hf b) hb
    have ha : 0 ≤ f a := h0.trans ((hf a).1 l hl)
    rw [hi (by omega)]
    refine mem_mk.2 ⟨by simp, fun h hh => ?_⟩
    have := mul_nonneg (by omega : 0 ≤ f b) (Int.ediv_nonneg ha (by omega : 0 ≤ f b))
    have := Int.mul_ediv_add_emod (f a) (f b)
    have := (hf a).2 h hh
    omega

end num

/-- The rules for numbers speak only of the node and its arguments. -/
theorem impliedNum_term {get : Nat → Itv} {i : Nat} {op : Op} {args : List Nat} :
    ∀ z ∈ impliedNum get i op args, z.1 = i ∨ z.1 ∈ args := by
  intro z hz
  unfold impliedNum at hz
  split at hz <;> grind [given, impliedDiv, impliedMod]

/-- The rules use only the domains of the node and its arguments. -/
theorem impliedNum_congr {get get' : Nat → Itv} {i : Nat} {op : Op} {args : List Nat}
    (h : ∀ j ∈ i :: args, get j = get' j) : impliedNum get i op args = impliedNum get' i op args := by
  unfold impliedNum impliedDiv impliedMod
  split <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h <;>
    simp only [h]

theorem impliedWord_congr {get get' : Nat → Dom} {i : Nat} {op : Op} {args : List Nat}
    (h : ∀ j ∈ i :: args, get j = get' j) :
    impliedWord get i op args = impliedWord get' i op args := by
  unfold impliedWord impliedShift
  split <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h <;>
    simp only [h]

/-- The rules for bit-vectors speak only of the node and its arguments. -/
theorem impliedWord_term {get : Nat → Dom} {i : Nat} {op : Op} {args : List Nat} :
    ∀ z ∈ impliedWord get i op args, z.1 = i ∨ z.1 ∈ args := by
  unfold impliedWord
  split <;> first
    | exact fun _ h => absurd h List.not_mem_nil
    | simp only [List.forall_mem_append, forall_mem_given]
      (repeat' apply And.intro) <;> (repeat' split) <;> simp [forall_mem_given, impliedShift]
    | simp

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

/-- To use the rules for numbers and bit-vectors, show that the node and its arguments
stand for numbers, and that the rules are sound for these. -/
theorem implied_of_num {op : Op} {args : List Nat} (hop : impliedByOp get i ⟨op, args⟩ =
      (impliedNum (fun j => (get j).itv) i op args).map (fun (j, I) => (j, .num I)) ++
        impliedWord get i op args)
    (hnum : ∀ j ∈ i :: args, (num? (v j)).isSome)
    (h : ∀ (get : Nat → Dom) (f : Nat → Int), (∀ j ∈ i :: args, num? (v j) = some (f j)) →
      (∀ j, (get j).Allows (f j)) →
      (∀ z ∈ impliedNum (fun j => (get j).itv) i op args, f z.1 ∈ z.2) ∧
        ∀ z ∈ impliedWord get i op args, z.2.Allows (f z.1)) :
    ∀ z ∈ impliedByOp get i ⟨op, args⟩, v z.1 ∈ z.2 := by
  have hf : ∀ j ∈ i :: args, num? (v j) = some ((num? (v j)).getD 0) := by
    intro j hj
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (hnum j hj)
    simp [hn]
  -- Terms that do not stand for numbers do not matter here.
  let get' (j : Nat) : Dom := if (num? (v j)).isSome then get j else .any
  have hget : ∀ j ∈ i :: args, get j = get' j := fun j hj => by simp only [get', hnum j hj, ite_true]
  have hmem : ∀ j, (get' j).Allows ((num? (v j)).getD 0) := by
    intro j
    simp only [get']
    cases hn : num? (v j) with
    | some n => exact Dom.allows_of_mem hn (hv j)
    | none => trivial
  obtain ⟨h1, h2⟩ := h get' _ hf hmem
  rw [hop, impliedWord_congr hget, impliedNum_congr fun j hj => congrArg Dom.itv (hget j hj)]
  simp only [List.forall_mem_append, List.mem_map, forall_exists_index, and_imp]
  constructor
  · rintro _ z hz rfl
    have hz' : z.1 ∈ i :: args := by simpa using impliedNum_term z hz
    exact Dom.mem_num_of (hf z.1 hz') (h1 z hz)
  · intro z hz
    have hz' : z.1 ∈ i :: args := by simpa using impliedWord_term z hz
    exact Dom.mem_of_allows (hf z.1 hz') (h2 z hz)

/-! ### Real numbers -/

theorem impliedReal_sound {op : Op} {args : List Nat} (h : op.Spec (args.map v) (v i)) :
    ∀ z ∈ impliedReal get i op args, v z.1 ∈ z.2 := by
  have span {j : Nat} {x : ℝ} (hj : v j = .Real x) : x ∈ (get j).span :=
    Dom.mem_span (hj ▸ hv j)
  have num {j : Nat} {n : Int} (hj : v j = .Numeral n) : n ∈ (get j).itv :=
    Dom.mem_itv (num?_numeral n) (hj ▸ hv j)
  unfold impliedReal
  split
  · next q =>
    generalize hi : v i = w at h
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, hi]
    exact Dom.mem_real_of (Span.mem_point q)
  · next a b =>
    obtain ⟨x, y, hargs, hi⟩ := spec_realAdd h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, hargs]
    have hr := span hi; have hx := span hargs.1; have hy := span hargs.2
    refine ⟨Dom.mem_real_of (Span.mem_add hx hy), Dom.mem_real_of ?_, Dom.mem_real_of ?_⟩
    · convert Span.mem_add hr (Span.mem_scale (k := -1) hy) using 1; push_cast; ring
    · convert Span.mem_add hr (Span.mem_scale (k := -1) hx) using 1; push_cast; ring
  · next a b =>
    obtain ⟨x, y, hargs, hi⟩ := spec_realMul h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    have hr := span hi; have hx := span hargs.1; have hy := span hargs.2
    have other {z w : ℝ} {S T : Span} (hz : z ∈ S) (hw : w ∈ T) (h : x * y = z * w) (c : Nat)
        (hc : v c = .Real w) :
        let S := if (get i).span.isPositive || (get i).span.isNegative then S.inter (S.without 0) else S
        ∀ d ∈ given ((get i).span.isPositive || (get i).span.isNegative) [(c, Dom.real (T.without 0))] ++
          given (S.isPositive || S.isNegative) [(c, Dom.real ((get i).span.mul S.inverse))],
          v d.1 ∈ d.2 := by
      have hzw (hr0 : ((get i).span.isPositive || (get i).span.isNegative) = true) :
          z ≠ ((0 : Rat) : ℝ) ∧ w ≠ ((0 : Rat) : ℝ) := by
        have := Span.ne_zero_of_sign hr0 hr
        rw [h] at this
        simpa using mul_ne_zero_iff.1 this
      intro S'
      have hz' : z ∈ S' := by
        dsimp only [S']
        split
        · next hr0 => exact Span.mem_inter hz (Span.mem_without hz (hzw hr0).1)
        · exact hz
      simp only [List.forall_mem_append, forall_mem_given, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, hc]
      refine ⟨fun hr0 => Dom.mem_real_of (Span.mem_without hw (hzw hr0).2), fun h0 => ?_⟩
      have hz0 := Span.ne_zero_of_sign h0 hz'
      refine Dom.mem_real_of ?_
      convert Span.mem_mul hr (Span.mem_inverse hz') using 1
      rw [h]; field_simp
    dsimp only
    split
    · next hab =>
      subst hab
      obtain rfl : x = y := by simpa [hargs.1] using hargs.2
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi,
        hargs.1]
      exact ⟨Dom.mem_real_of (Span.mem_inter (Span.mem_mul hx hx)
        (Span.mem_lower ⟨by simpa using mul_self_nonneg x, by simp⟩)),
        Dom.mem_real_of (Span.mem_ofSquare hr hx)⟩
    · refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, ?_⟩, ?_⟩
      · simpa [hi] using Dom.mem_real_of (Span.mem_mul hx hy)
      · exact other hx hy rfl b hargs.2
      · exact other hy hx (mul_comm x y) a hargs.1
  · next a b =>
    obtain ⟨x, y, c, hargs, hi, hc⟩ := spec_realLe h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    have hr := Dom.mem_itv (by rw [hi]; rfl) (hv i)
    have hx := span hargs.1; have hy := span hargs.2
    simp only [List.forall_mem_append, forall_mem_given, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, hi, hargs, Dom.mem_bool]
    refine ⟨⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
    · have hxy : x ≤ y := hc.1 (by have := one_le_of_isTrue hr h; cases c <;> simp_all)
      refine ⟨Dom.mem_real_of ⟨by simp, fun u hu => ?_⟩, Dom.mem_real_of ⟨fun l hl => ?_, by simp⟩⟩
      · exact ⟨hxy.trans (hy.2 u hu).1, fun hs => hxy.trans_lt ((hy.2 u hu).2 hs)⟩
      · exact ⟨(hx.1 l hl).1.trans hxy, fun hs => ((hx.1 l hl).2 hs).trans_le hxy⟩
    · have hxy : y < x := not_le.1 fun h' => by
        have := le_zero_of_isFalse hr h
        rw [hc.2 h'] at this; simp at this
      refine ⟨Dom.mem_real_of ⟨fun l hl => ?_, by simp⟩, Dom.mem_real_of ⟨by simp, fun u hu => ?_⟩⟩
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hl
        have := (hy.1 m hm).1.trans_lt hxy
        exact ⟨this.le, fun _ => this⟩
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hu
        have := hxy.trans_le (hx.2 m hm).1
        exact ⟨this.le, fun _ => this⟩
    · exact hc.2 (Span.le_of_atMost h hx hy)
    · have := not_le.2 (Span.lt_of_lessThan h hy hx)
      simpa [this] using hc
  · next a b =>
    obtain ⟨x, y, z, hargs, hi, hz⟩ := spec_realDiv h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    split
    · next k hk =>
      simp only [forall_mem_given, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, bne_iff_ne, hi, hargs.1]
      intro h0
      have h0 : (k : ℝ) ≠ 0 := by exact_mod_cast h0
      have hy := Span.eq_of_point? (span hargs.2) hk
      have hz := hz (hy ▸ h0)
      rw [hy] at hz
      refine ⟨Dom.mem_real_of ?_, Dom.mem_real_of ?_⟩
      · convert Span.mem_scale (k := k⁻¹) (span hargs.1) using 1
        rw [hz]; push_cast; field_simp
      · convert Span.mem_scale (k := k) (span hi) using 1
        rw [hz]; field_simp
    · simp
  · next a =>
    obtain ⟨n, hargs, hi⟩ := spec_toReal h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, hargs]
    exact ⟨Dom.mem_real_of (Span.mem_ofItv (num hargs)),
      Dom.mem_num_of (num?_numeral n) (Span.mem_integers (span hi))⟩
  · next a =>
    obtain ⟨x, hargs, hi⟩ := spec_floor h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, hargs]
    refine ⟨Dom.mem_num_of (num?_numeral _) (Span.mem_floors (span hargs)),
      Dom.mem_real_of ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hl
      have : m ≤ ⌊x⌋ := (num hi).1 m hm
      exact ⟨by simpa using Int.le_floor.1 this, by simp⟩
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hu
      have : ⌊x⌋ ≤ m := (num hi).2 m hm
      have : x < (m + 1 : Int) := Int.floor_lt.1 (by omega)
      have : x < ((m + 1 : Rat) : ℝ) := by simpa using this
      exact ⟨this.le, fun _ => this⟩
  · simp

omit hv in
theorem impliedRealEq_sound {r : Itv} {a b : Nat} {S T : Span} (hne : r.isFalse = true → v a ≠ v b)
    (ha : v a ∈ Dom.real S) (hb : v b ∈ Dom.real T) :
    ∀ z ∈ impliedRealEq r a b S T, v z.1 ∈ z.2 := by
  obtain ⟨x, hx, hS⟩ := ha
  obtain ⟨y, hy, hT⟩ := hb
  rw [hx, hy] at hne
  simp only [impliedRealEq, List.forall_mem_append]
  constructor <;> split
  · next q hq =>
    simp only [forall_mem_given, List.mem_cons, List.not_mem_nil, or_false, forall_eq, hy]
    refine fun h => Dom.mem_real_of (Span.mem_without hT fun hq' => hne h ?_)
    rw [Span.eq_of_point? hS hq, hq']
  · simp
  · next q hq =>
    simp only [forall_mem_given, List.mem_cons, List.not_mem_nil, or_false, forall_eq, hx]
    refine fun h => Dom.mem_real_of (Span.mem_without hS fun hq' => hne h ?_)
    rw [Span.eq_of_point? hT hq, hq']
  · simp

omit hv in
theorem impliedTextEq_sound {r : Itv} {a b : Nat} {x y : Dom} (hne : r.isFalse = true → v a ≠ v b)
    (ha : v a ∈ x) (hb : v b ∈ y) (hax : ∃ s, v a = textValue s) (hbx : ∃ s, v b = textValue s) :
    ∀ z ∈ impliedTextEq r a b x y, v z.1 ∈ z.2 := by
  obtain ⟨s, hs⟩ := hax
  obtain ⟨t, ht⟩ := hbx
  simp only [impliedTextEq, List.forall_mem_append]
  constructor <;> split
  · next u hu =>
    simp only [forall_mem_given, List.mem_cons, List.not_mem_nil, or_false, forall_eq, ht]
    refine fun h => Dom.mem_text_of (TextSet.has_except.2 fun hm => hne h ?_)
    rw [Dom.eq_of_text? ha hu, ht, List.mem_singleton.1 hm]
  · simp
  · next u hu =>
    simp only [forall_mem_given, List.mem_cons, List.not_mem_nil, or_false, forall_eq, hs]
    refine fun h => Dom.mem_text_of (TextSet.has_except.2 fun hm => hne h ?_)
    rw [Dom.eq_of_text? hb hu, hs, List.mem_singleton.1 hm]
  · simp

theorem eq_sound {a b : Nat} {c : Bool} (hc : v i = .Boolean c)
    (ht : __smtx_typeof_value (v a) = __smtx_typeof_value (v b)) (h : c = true ↔ v a = v b) :
    ∀ z ∈ impliedByOp get i ⟨.eq, [a, b]⟩, v z.1 ∈ z.2 := by
  have hr := Dom.mem_itv (by rw [hc]; rfl) (hv i)
  have ha := hv a; have hb := hv b
  have eq_of_true (h' : (get i).itv.isTrue = true) : v a = v b := by
    have := one_le_of_isTrue hr h'
    cases c <;> simp_all
  have ne_of_false (h' : (get i).itv.isFalse = true) : v a ≠ v b := by
    have := le_zero_of_isFalse hr h'
    cases c <;> simp_all
  simp only [impliedByOp, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hc, Dom.mem_bool]
  refine ⟨⟨⟨⟨⟨fun h' => ?_, fun h' => ?_⟩, fun h' => ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · have := eq_of_true h'
    exact ⟨this ▸ hb, this ▸ ha⟩
  · by_contra hne
    have hab := h.1 (by simpa using hne)
    exact Dom.not_mem_of_isEmpty h' (Dom.mem_meet ha (hab ▸ hb))
  · exact h.2 (Dom.eq_of_samePoint h' ha hb ht)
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
  · split
    · next S T hS hT => exact impliedRealEq_sound ne_of_false (hS ▸ ha) (hT ▸ hb)
    · next S T hS hT =>
      obtain ⟨s, hs, _⟩ := Dom.mem_text.1 (hS ▸ ha)
      obtain ⟨t, ht, _⟩ := Dom.mem_text.1 (hT ▸ hb)
      exact impliedTextEq_sound ne_of_false ha hb ⟨s, hs⟩ ⟨t, ht⟩
    · simp

theorem ite_sound {c a b : Nat} {t : Bool} (hc : v c = .Boolean t)
    (h : v i = if t then v a else v b) :
    ∀ z ∈ impliedByOp get i ⟨.ite, [c, a, b]⟩, v z.1 ∈ z.2 := by
  have ht := Dom.mem_itv (by rw [hc]; rfl) (hv c)
  have hr := hv i; have ha := hv a; have hb := hv b
  simp only [impliedByOp, List.forall_mem_append, forall_mem_given, List.mem_cons,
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

/-- What an operator implies about domains is true of the values in them. -/
theorem test_sound {a : Nat} {d : Datatype} {c : Nat} {u : SmtValue} {b : Bool} (ha : v a = u)
    (hi : v i = .Boolean b) (hu : __smtx_typeof_value u = Srt.toSmt (.datatype d))
    (hb : b = true ↔ ∃ us, u = d.built c us) :
    ∀ z ∈ impliedByOp get i ⟨.test d c, [a]⟩, v z.1 ∈ z.2 := by
  subst ha
  have hr := Dom.mem_itv (by rw [hi]; rfl) (hv i)
  obtain ⟨c', us, _, _, _, hbuilt⟩ := d.exists_built hu
  have hc : built? (v a) = some c' := by rw [hbuilt, d.built?_built]
  have hb : b = true ↔ c = c' := hb.trans
    ⟨fun ⟨vs, h⟩ => (d.built_inj (h.symm.trans hbuilt)).1, fun h => ⟨us, h ▸ hbuilt⟩⟩
  simp only [impliedByOp, List.forall_mem_append, forall_mem_given, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq]
  refine ⟨fun h => ?_, ?_⟩
  · have := one_le_of_isTrue hr h
    refine Dom.mem_oneOf.2 ⟨c', hc, ?_⟩
    rw [hb.1 (by cases b <;> simp_all)]
    simp
  · split
    · next n s hs =>
      obtain ⟨c'', hc'', hmem⟩ := Dom.mem_oneOf.1 (hs ▸ hv a)
      obtain rfl : c' = c'' := by simpa [hc] using hc''
      simp only [List.forall_mem_append, forall_mem_given, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, hi, Dom.mem_bool, Bool.not_eq_true', beq_iff_eq]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
      · have := le_zero_of_isFalse hr h
        have hne : c ≠ c' := fun h => by cases b <;> simp_all
        refine Dom.mem_oneOf.2 ⟨c', hc, ?_⟩
        simp [hmem, hne]
      · rw [Bool.eq_false_iff]
        intro h'
        rw [hb.1 h', hmem] at h
        simp at h
      · refine hb.2 ?_
        rw [h, Nat.testBit_two_pow] at hmem
        simpa using hmem
    · simp

omit hv in
/-- A domain with one value says what the value is. -/
theorem eq_of_value? {d : Dom} {s : Srt} {u w : Val} (hw : w.IsPlain s) (hd : w.plain ∈ d)
    (h : d.value? s = some u) : w = u := by
  cases hw with
  | bool => simp [Dom.value?] at h
  | int n =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    have := Dom.num?_of_point? hd hm
    rw [Val.plain, num?_numeral, Option.some.injEq] at this
    rw [this]
  | @text t _ =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [textValue_inj (Dom.eq_of_text? hd hm)]

theorem mapM_value? : ∀ {args : List Nat} {ss : List Srt} {vs ws : List Val},
    List.Forall₂ Val.IsPlain ws ss → args.map v = ws.map Val.plain →
    ((args.zip ss).mapM fun (a, s) => (get a).value? s) = some vs → ws = vs
  | [], _, vs, ws, _, hargs, h => by
    obtain rfl := List.map_eq_nil_iff.1 hargs.symm
    simpa using h
  | a :: args, _, vs, [], _, hargs, _ => by simp at hargs
  | a :: args, _, vs, w :: ws, .cons hw hws, hargs, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at hargs
    rw [List.zip_cons_cons, List.mapM_cons] at h
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨u, hu, us, hus, rfl⟩ := h
    rw [eq_of_value? hw (hargs.1 ▸ hv a) hu, mapM_value? hws hargs.2 hus]

omit hv in
theorem range_sound {f : TextOp} {vs : List Val} {w : Val} (h : f.Means vs w)
    (hw : w.IsPlain f.result) (hf : f.result = .int) : w.plain ∈ Dom.num f.range := by
  obtain ⟨n, rfl⟩ := (hf ▸ hw).eq_int
  refine Dom.mem_num_of (num?_numeral n) ?_
  cases h with
  | difference => exact Itv.mem_top n
  | value h =>
    unfold TextOp.value at h
    split at h <;> simp only [Option.some.injEq, Val.int.injEq, reduceCtorEq] at h
    all_goals subst h; simp only [TextOp.range]
    · exact Itv.mem_atLeast.2 (by omega)
    · refine Itv.mem_atLeast.2 ?_
      unfold Text.indexOf
      split
      · omega
      · split <;> omega
    · refine Itv.mem_mk.2 ⟨?_, ?_⟩ <;> simp only [Option.some.injEq, forall_eq'] <;>
        unfold Text.toCode <;> split <;> (try split) <;> omega
    · refine Itv.mem_atLeast.2 ?_
      unfold Text.toInt
      split <;> omega
    · refine Itv.mem_atLeast.2 ?_
      unfold Regex.indexIn
      split
      · omega
      · split <;> omega

theorem impliedText_sound {f : TextOp} {args : List Nat} (h : Op.Spec (.text f) (args.map v) (v i)) :
    ∀ z ∈ impliedText get i f args, v z.1 ∈ z.2 := by
  generalize hargs : args.map v = us at h
  generalize hi : v i = w at h
  cases h with
  | @text _ vs w hvs h hw =>
    simp only [impliedText, List.forall_mem_append, forall_mem_given, beq_iff_eq, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, hi]
    refine ⟨range_sound h hw, ?_⟩
    split
    · next us hus =>
      obtain rfl := mapM_value? hv hvs hargs hus
      split
      · simp
      split
      · next d hd =>
        obtain ⟨u, hu, hd⟩ := Option.bind_eq_some_iff.1 hd
        obtain rfl := (TextOp.eval_spec hu).2.2 _ h
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, hi]
        generalize f.result = s at hw
        cases hw <;> simp only [Val.dom, Option.some.injEq] at hd <;> subst hd
        · exact Dom.mem_bool.2 rfl
        · next n => exact Dom.mem_num_of (num?_numeral n) (Itv.mem_point.2 rfl)
        · next s _ => exact Dom.mem_text_of (TextSet.has_only.2 rfl)
      · simp
    · simp

theorem impliedByOp_sound {n : Node} (h : n.op.Spec (n.args.map v) (v i)) :
    ∀ z ∈ impliedByOp get i n, v z.1 ∈ z.2 := by
  obtain ⟨op, args⟩ := n
  simp only at h
  have hspec := h
  generalize hargs : args.map v = us at h
  generalize hi : v i = w at h
  have hmod (n w : Nat) : n % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  cases h with
  | text => exact impliedText_sound hv hspec
  | const | apply | var | «forall» | witness | read | write | difference | setDifference | emptySet
  | singleton | setOp | member | isSingleton =>
    simp [impliedByOp, impliedReal, impliedNum, impliedWord]
  | real | realAdd | realMul | realLe | realDiv | toReal | floor =>
    simpa only [impliedByOp, impliedNum, impliedWord, List.map_nil, List.append_nil]
      using impliedReal_sound hv hspec
  | bool =>
    obtain rfl := List.map_eq_nil_iff.1 hargs
    refine implied_of_num hv rfl (by simp [hi]) fun _ f hf _ => ⟨?_, by simp [impliedWord]⟩
    have := hf i (by simp)
    simp_all [impliedNum, mem_point, bit]
  | int =>
    obtain rfl := List.map_eq_nil_iff.1 hargs
    refine implied_of_num hv rfl (by simp [hi]) fun _ f hf _ => ⟨?_, by simp [impliedWord]⟩
    have := hf i (by simp)
    simp_all [impliedNum, mem_point]
  | eq ht hb =>
    obtain ⟨a, b, rfl, rfl, rfl⟩ := map_eq_two hargs
    exact eq_sound hv hi ht hb
  | ite ht =>
    obtain ⟨c, a, b, rfl, hc, rfl, rfl⟩ := map_eq_three hargs
    exact ite_sound hv hc hi
  | word hn =>
    obtain rfl := List.map_eq_nil_iff.1 hargs
    refine implied_of_num hv rfl (by simp [hi, num?_wordValue hn]) fun _ f hf hm =>
      ⟨by simp [impliedNum], ?_⟩
    have := hf i (by simp)
    rw [hi, num?_wordValue hn, Option.some.injEq] at this
    exact word_sound this.symm
  | not | div hk | mod hk =>
    obtain ⟨a, rfl, ha⟩ := map_eq_one hargs
    refine implied_of_num hv rfl (by simp [hi, ha]) fun _ f hf hm => ⟨?_, by simp [impliedWord]⟩
    have hm := fun j => (hm j).itv
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha,
      num?_boolean, num?_numeral, Option.some.injEq] at hf
    first
      | exact not_sound hm hf.2.symm hf.1.symm
      | exact impliedDiv_sound hm fun _ => by rw [← hf.1, ← hf.2]
      | exact impliedMod_sound hm fun _ => by rw [← hf.1, ← hf.2]
  | and | or | add | mul | le | quotient h | remainder h =>
    obtain ⟨a, b, rfl, ha, hb⟩ := map_eq_two hargs
    refine implied_of_num hv rfl (by simp [hi, ha, hb]) fun _ f hf hm => ⟨?_, by simp [impliedWord]⟩
    have hm := fun j => (hm j).itv
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha, hb,
      num?_boolean, num?_numeral, Option.some.injEq] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    first
      | exact and_sound hm h2.symm h3.symm h1.symm
      | exact or_sound hm h2.symm h3.symm h1.symm
      | exact add_sound hm (by rw [← h1, ← h2, ← h3])
      | exact mul_sound hm (by rw [← h1, ← h2, ← h3])
      | exact le_sound hm (by rw [← h1, ← h2, ← h3])
      | exact quotient_sound hm fun hb => by rw [← h1, ← h2, ← h3]; exact h (h3 ▸ hb)
      | exact remainder_sound hm fun hb => by rw [← h1, ← h2, ← h3]; exact h (h3 ▸ hb)
  | wordLt hx hy =>
    obtain ⟨a, b, rfl, ha, hb⟩ := map_eq_two hargs
    have ha := congrArg num? ha; have hb := congrArg num? hb; have hi := congrArg num? hi
    simp only [num?_wordValue hx, num?_wordValue hy, num?_boolean] at ha hb hi
    refine implied_of_num hv rfl (by simp [hi, ha, hb]) fun _ f hf hm => ⟨?_, by simp [impliedWord]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha, hb,
      Option.some.injEq] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    exact wordLt_sound (fun j => (hm j).itv) (by rw [← h1, ← h2, ← h3]; simp)
  | @construct d c ss _ _ _ =>
    simp only [impliedByOp, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    rw [hi, Dom.mem_oneOf]
    exact ⟨c, d.built?_built c _, by simp⟩
  | select | distinct => simp [impliedByOp, impliedReal, impliedNum, impliedWord]
  | @test d c u b hu hb =>
    obtain ⟨a, rfl, ha⟩ := map_eq_one hargs
    exact test_sound hv ha hi hu hb
  | wordToInt hx =>
    obtain ⟨a, rfl, ha⟩ := map_eq_one hargs
    have ha := congrArg num? ha; have hi := congrArg num? hi
    simp only [num?_wordValue hx, num?_numeral] at ha hi
    refine implied_of_num hv rfl (by simp [hi, ha]) fun _ f hf hm => ⟨?_, by simp [impliedWord]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha,
      Option.some.injEq] at hf
    exact wordToInt_sound (fun j => (hm j).itv) (by rw [← hf.1, ← hf.2])
  | @intToWord w x =>
    obtain ⟨a, rfl, ha⟩ := map_eq_one hargs
    have hpos := two_pow_pos' w
    have h0 := Int.emod_nonneg x hpos.ne'
    have hlt := Int.emod_lt_of_pos x hpos
    have hi := congrArg num? hi
    rw [num?_wordValue (by omega), Int.toNat_of_nonneg h0] at hi
    refine implied_of_num hv rfl (by simp [hi, ha]) fun _ f hf hm => ⟨by simp [impliedNum], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha,
      num?_numeral, Option.some.injEq] at hf
    exact intToWord_sound hm hf.2.symm hf.1.symm
  | @wordUnary g w x hx =>
    obtain ⟨a, rfl, ha⟩ := map_eq_one hargs
    have ha := congrArg num? ha; have hi := congrArg num? hi
    simp only [num?_wordValue hx, num?_wordValue (hmod _ _)] at ha hi
    refine implied_of_num hv rfl (by simp [hi, ha]) fun _ f hf hm => ⟨by simp [impliedNum], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha,
      Option.some.injEq] at hf
    obtain ⟨h1, h2⟩ := hf
    cases g with
    | not =>
      rw [WordUnary.apply, Nat.mod_eq_of_lt (by have := Nat.two_pow_pos w; omega)] at h1
      exact wordNot_sound hm h2.symm hx h1.symm
    | neg => exact wordNeg_sound hm h2.symm hx h1.symm
    | lowest =>
      have := lowestFrom_le x w 0
      have := Nat.lt_two_pow_self (n := w)
      rw [WordUnary.apply, Nat.mod_eq_of_lt (by omega)] at h1
      exact wordLowest_sound hm h2.symm hx h1.symm
    | highest =>
      rw [WordUnary.apply, Nat.mod_eq_of_lt (log2_lt_two_pow hx)] at h1
      exact wordHighest_sound hm h2.symm hx h1.symm
  | extract hl _ hx =>
    obtain ⟨a, rfl, ha⟩ := map_eq_one hargs
    have ha := congrArg num? ha; have hi := congrArg num? hi
    simp only [num?_wordValue hx, num?_wordValue (hmod _ _)] at ha hi
    refine implied_of_num hv rfl (by simp [hi, ha]) fun _ f hf hm => ⟨by simp [impliedNum], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha,
      Option.some.injEq] at hf
    exact extract_sound hm hl hf.2.symm hf.1.symm
  | @zeroExtend w k x hx =>
    obtain ⟨a, rfl, ha⟩ := map_eq_one hargs
    have ha := congrArg num? ha; have hi := congrArg num? hi
    simp only [num?_wordValue hx, num?_wordValue (hmod _ _)] at ha hi
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))] at hi
    refine implied_of_num hv rfl (by simp [hi, ha]) fun _ f hf hm => ⟨by simp [impliedNum], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha,
      Option.some.injEq] at hf
    exact zeroExtend_sound hm hf.2.symm hf.1.symm
  | @signExtend w k x hx =>
    obtain ⟨a, rfl, ha⟩ := map_eq_one hargs
    have ha := congrArg num? ha; have hi := congrArg num? hi
    simp only [num?_wordValue hx, num?_wordValue (hmod _ _)] at ha hi
    have hle : 2 ^ w ≤ 2 ^ (k + w) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.mod_eq_of_lt (by unfold Eremos.signExtend; split <;> omega)] at hi
    refine implied_of_num hv rfl (by simp [hi, ha]) fun _ f hf hm => ⟨by simp [impliedNum], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha,
      Option.some.injEq] at hf
    exact signExtend_sound hm hf.2.symm hx hf.1.symm
  | @concat u w x y hx hy =>
    obtain ⟨a, b, rfl, ha, hb⟩ := map_eq_two hargs
    have ha := congrArg num? ha; have hb := congrArg num? hb; have hi := congrArg num? hi
    simp only [num?_wordValue hx, num?_wordValue hy, num?_wordValue (hmod _ _)] at ha hb hi
    have hlt : x * 2 ^ w + y < 2 ^ (u + w) := by
      have : (x + 1) * 2 ^ w ≤ 2 ^ u * 2 ^ w := Nat.mul_le_mul_right _ hx
      rw [Nat.pow_add]; rw [Nat.add_mul] at this; omega
    rw [Nat.mod_eq_of_lt hlt] at hi
    refine implied_of_num hv rfl (by simp [hi, ha, hb]) fun _ f hf hm => ⟨by simp [impliedNum], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha, hb,
      Option.some.injEq] at hf
    exact Eremos.concat_sound hm hf.2.1.symm hf.2.2.symm hy hf.1.symm
  | @wordBinary g w x y hx hy =>
    obtain ⟨a, b, rfl, ha, hb⟩ := map_eq_two hargs
    have ha := congrArg num? ha; have hb := congrArg num? hb; have hi := congrArg num? hi
    simp only [num?_wordValue hx, num?_wordValue hy, num?_wordValue (hmod _ _)] at ha hb hi
    refine implied_of_num hv rfl (by simp [hi, ha, hb]) fun _ f hf hm => ⟨by simp [impliedNum], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hi, ha, hb,
      Option.some.injEq] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    have hpos := Nat.two_pow_pos w
    cases g <;> simp only [WordBinary.apply] at h1
    case and =>
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)] at h1
      exact wordAnd_sound hm h2.symm h3.symm h1.symm
    case or =>
      rw [Nat.mod_eq_of_lt (Nat.or_lt_two_pow hx hy)] at h1
      exact wordOr_sound hm h2.symm h3.symm h1.symm
    case xor =>
      rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx hy)] at h1
      exact wordXor_sound hm h2.symm h3.symm h1.symm
    case add => exact wordAdd_sound hm h2.symm h3.symm hx hy h1.symm
    case mul => exact wordMul_sound hm h2.symm h3.symm hx hy h1.symm
    case udiv =>
      rw [Nat.mod_eq_of_lt (by have := Nat.div_le_self x y; split <;> omega)] at h1
      exact wordUdiv_sound hm h2.symm h3.symm h1.symm
    case urem =>
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le x y) hx)] at h1
      exact wordUrem_sound hm h2.symm h3.symm h1.symm
    case shl => exact wordShl_sound hm h2.symm h3.symm h1.symm
    case lshr =>
      rw [Nat.mod_eq_of_lt (by have := Nat.div_le_self x (2 ^ y); split <;> omega)] at h1
      exact wordLshr_sound hm h2.symm h3.symm h1.symm

/-- What a node implies about domains is true of the values in them. -/
theorem implied_sound {n : Node} (h : n.op.Spec (n.args.map v) (v i)) :
    ∀ z ∈ implied get i n, v z.1 ∈ z.2 := by
  simp only [implied, List.forall_mem_append, forall_mem_given, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq]
  exact ⟨impliedByOp_sound hv h, fun _ => Dom.mem_reduce (hv i)⟩

end dom

end Eremos
