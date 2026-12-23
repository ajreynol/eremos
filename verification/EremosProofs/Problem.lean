import Eremos.Problem

/-!
# Facts about problems

What an engine's proof needs to know about sorts and values. Nothing here
mentions Logos: `verification/EremosProofs/Bridge.lean` makes the connection once,
for every engine.

* `Problem.fold_getD` says what a pass computes for one node.
* `Problem.fold_rel` relates two passes over the same problem.
* `Problem.value_eq` gives the value of a node in terms of its children's.
* `Problem.srt_value` says that the value of a node has the node's sort.
-/

namespace Eremos

/-! ## Children -/

/-- `f` and `g` agree on the children of `n`. -/
def Node.Agree {α : Type u} (n : Node) (f g : Nat → α) : Prop :=
  ∀ a ∈ n.children, f a = g a

theorem Node.sort_congr {n : Node} {f g : Nat → Option Srt} (h : n.Agree f g) :
    n.sort f = n.sort g := by
  cases n <;> simp_all [Node.Agree, Node.children, Node.sort]

theorem Node.value_congr {n : Node} {ρ : Assignment} {f g : Nat → Val} (h : n.Agree f g) :
    n.value ρ f = n.value ρ g := by
  cases n with
  | const s x => cases s <;> rfl
  | _ => simp_all [Node.Agree, Node.children, Node.value]

/-- The children of a well-sorted node are well-sorted. -/
theorem Node.sort_children {n : Node} {f : Nat → Option Srt} (h : (n.sort f).isSome) :
    ∀ a ∈ n.children, (f a).isSome := by
  cases n <;> simp_all [Node.children, Node.sort] <;> grind

namespace Problem

/-! ## Passes -/

section fold

variable {α : Type u} [Inhabited α] (p : Problem) (step : (Nat → α) → Node → α)

theorem size_fold : (p.fold step).size = p.nodes.size := by
  unfold fold
  refine Array.foldl_induction (motive := fun i (acc : Array α) => acc.size = i) (by simp) ?_
  intro i acc h
  simp [h]

/-- What a pass computes for a node, given what it computes for earlier ones. -/
theorem fold_getD (i : Nat) (hi : i < p.nodes.size) :
    (p.fold step).getD i default =
      step (fun a => if a < i then (p.fold step).getD a default else default) p.nodes[i] := by
  -- After `k` nodes, the entries so far satisfy the equation.
  have key : ∀ (j : Nat) (hj : j < p.nodes.size), j < (p.fold step).size →
      (p.fold step).getD j default =
        step (fun a => if a < j then (p.fold step).getD a default else default) p.nodes[j] := by
    unfold fold
    refine Array.foldl_induction
      (motive := fun k (acc : Array α) => acc.size = k ∧ ∀ (j : Nat) (hj : j < p.nodes.size),
        j < acc.size → acc.getD j default =
          step (fun a => if a < j then acc.getD a default else default) p.nodes[j])
      (by simp) ?_ |>.2
    rintro ⟨k, hk⟩ acc ⟨hsize, hacc⟩
    refine ⟨by simp [hsize], fun j hj hlt => ?_⟩
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push] at hacc ⊢
    simp only [Array.size_push] at hlt
    by_cases hjk : j = acc.size
    · subst hjk
      simp only [↓reduceIte, Option.getD_some, Fin.getElem_fin]
      subst hsize
      congr 1
      funext a
      by_cases ha : a < acc.size
      · simp [ha, Nat.ne_of_lt ha]
      · simp [ha]
    · have hj' : j < acc.size := by omega
      simp only [hjk, ↓reduceIte]
      rw [hacc j hj hj']
      congr 1
      funext a
      by_cases ha : a < j
      · simp [ha, show a ≠ acc.size by omega]
      · simp [ha]
  exact key i hi (by rw [size_fold]; exact hi)

theorem fold_getD_of_le (i : Nat) (hi : p.nodes.size ≤ i) :
    (p.fold step).getD i default = default := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rwa [size_fold])]
  rfl

end fold

/-- If `R` holds between the defaults, and each step preserves it, then it holds
between the results of two passes. -/
theorem fold_rel {α : Type u} {β : Type v} [Inhabited α] [Inhabited β] (p : Problem)
    {f : (Nat → α) → Node → α} {g : (Nat → β) → Node → β} (R : α → β → Prop)
    (h0 : R default default)
    (h : ∀ n s t, (∀ a, R (s a) (t a)) → R (f s n) (g t n)) (i : Nat) :
    R ((p.fold f).getD i default) ((p.fold g).getD i default) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < p.nodes.size
    · rw [fold_getD _ _ _ hi, fold_getD _ _ _ hi]
      refine h _ _ _ fun a => ?_
      by_cases ha : a < i <;> simp only [ha, ↓reduceIte]
      · exact ih a ha
      · exact h0
    · rw [fold_getD_of_le _ _ _ (Nat.le_of_not_lt hi), fold_getD_of_le _ _ _ (Nat.le_of_not_lt hi)]
      exact h0

/-! ## Sorts and values -/

/-- The sort of a node, if it is well-sorted. -/
def sortOf (p : Problem) (i : Nat) : Option Srt := p.sorts.getD i none

/-- The value of a node under `ρ`. -/
def value (p : Problem) (ρ : Assignment) (i : Nat) : Val := (p.values ρ).getD i default

theorem holds_iff {p : Problem} {ρ : Assignment} :
    p.holds ρ = true ↔ ∀ a ∈ p.asserts, (p.value ρ a).asBool = true := by
  simp only [holds, value, Array.all_eq_true']

theorem lt_size_of_sortOf {p : Problem} {i : Nat} {s : Srt} (h : p.sortOf i = some s) :
    i < p.nodes.size := by
  refine Decidable.byContradiction fun hi => ?_
  rw [sortOf, sorts, show (none : Option Srt) = default from rfl,
    fold_getD_of_le _ _ _ (Nat.le_of_not_lt hi)] at h
  exact absurd h (by simp [show (default : Option Srt) = none from rfl])

variable {p : Problem} (hp : p.wellFormed = true)
include hp

theorem isSome_sortOf {i : Nat} (hi : i < p.nodes.size) : (p.sortOf i).isSome := by
  simp only [wellFormed, Bool.and_eq_true, Array.all_eq_true] at hp
  have h : i < p.sorts.size := by rw [sorts, size_fold]; exact hi
  have := hp.1 i h
  simpa [sortOf, h] using this

theorem sortOf_assert {a : Nat} (ha : a ∈ p.asserts) : p.sortOf a = some .bool := by
  simp only [wellFormed, Bool.and_eq_true, Array.all_eq_true'] at hp
  simpa [sortOf] using hp.2 a ha

/-- The nodes of a well-formed problem refer only to earlier ones. -/
theorem child_lt {i : Nat} (hi : i < p.nodes.size) : ∀ a ∈ p.nodes[i].children, a < i := by
  intro a ha
  have h := isSome_sortOf hp hi
  rw [sortOf, sorts, show (none : Option Srt) = default from rfl, fold_getD _ _ _ hi] at h
  have := Node.sort_children h a ha
  by_cases hlt : a < i
  · exact hlt
  · simp [hlt] at this
    exact absurd this (by decide)

/-- The sort of a node, from the sorts of its children. -/
theorem sortOf_eq {i : Nat} (hi : i < p.nodes.size) :
    p.sortOf i = p.nodes[i].sort p.sortOf := by
  rw [sortOf, sorts, show (none : Option Srt) = default from rfl, fold_getD _ _ _ hi]
  exact Node.sort_congr fun a ha => by simp [child_lt hp hi a ha, sortOf, sorts]; rfl

/-- The value of a node, from the values of its children. -/
theorem value_eq (ρ : Assignment) {i : Nat} (hi : i < p.nodes.size) :
    p.value ρ i = p.nodes[i].value ρ (p.value ρ) := by
  rw [value, values, fold_getD _ _ _ hi]
  exact Node.value_congr fun a ha => by simp [child_lt hp hi a ha, value, values]

omit hp in
/-- The value of a well-sorted node has its sort. -/
theorem srt_value (ρ : Assignment) {i : Nat} {s : Srt} (h : p.sortOf i = some s) :
    (p.value ρ i).srt = s := by
  refine fold_rel p (f := Node.sort) (g := Node.value ρ)
    (fun s v => ∀ t, s = some t → v.srt = t) (by simp [show (default : Option Srt) = none from rfl])
    ?_ i s h
  intro n f g hfg t ht
  cases n with
  | const s x => cases s <;> simp_all [Node.sort, Node.value, Val.srt]
  | ite c a b =>
    simp only [Node.sort] at ht
    split at ht
    · next h =>
      simp only [Node.value]
      split
      · exact hfg a t ht
      · exact hfg b t (h.2 ▸ ht)
    · simp at ht
  | _ => simp_all [Node.sort, Node.value, Val.srt]

end Problem

end Eremos
