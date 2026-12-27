import Eremos.Problem
import Mathlib.Data.List.Forall2

/-!
# Facts about problems

What a pass over a problem computes, and what being well-formed gives.
-/

namespace Eremos

/-! ## Operators on arrays and sets -/

theorem Op.sort_read {ss : List Srt} {s : Srt} (h : Op.sort .read ss = some s) :
    ∃ t, ss = [.array t s, t] := by
  unfold Op.sort at h
  split at h <;> try contradiction
  · obtain ⟨hu, hs⟩ := Option.ite_none_right_eq_some.1 h
    exact ⟨_, by rw [hu, Option.some.inj hs]⟩

theorem Op.sort_write {ss : List Srt} {s : Srt} (h : Op.sort .write ss = some s) :
    ∃ t u, ss = [.array t u, t, u] ∧ s = .array t u := by
  unfold Op.sort at h
  split at h <;> try contradiction
  · obtain ⟨⟨rfl, rfl⟩, h⟩ := Option.ite_none_right_eq_some.1 h
    exact ⟨_, _, rfl, (Option.some.inj h).symm⟩

theorem Op.sort_difference {ss : List Srt} {s : Srt} (h : Op.sort .difference ss = some s) :
    (∃ t, ss = [.array s t, .array s t]) ∨ ss = [.set s, .set s] := by
  unfold Op.sort at h
  split at h <;> try contradiction
  · obtain ⟨hu, hs⟩ := Option.ite_none_right_eq_some.1 h
    exact .inl ⟨_, by rw [hu, Option.some.inj hs]⟩
  · obtain ⟨hu, hs⟩ := Option.ite_none_right_eq_some.1 h
    exact .inr (by rw [hu, Option.some.inj hs])

theorem Op.sort_setOp {f : SetOp} {ss : List Srt} {s : Srt} (h : Op.sort (.setOp f) ss = some s) :
    ∃ t, ss = [.set t, .set t] ∧ s = .set t := by
  unfold Op.sort at h
  split at h <;> try contradiction
  · obtain ⟨hu, hs⟩ := Option.ite_none_right_eq_some.1 h
    exact ⟨_, by rw [hu], (Option.some.inj hs).symm⟩

namespace Problem

/-! ## Passes -/

section fold

variable {α : Type u} [Inhabited α] (p : Problem) (step : Op → List α → α)

theorem size_fold : (p.fold step).size = p.nodes.size := by
  unfold fold
  refine Array.foldl_induction (motive := fun i (acc : Array α) => acc.size = i) (by simp) ?_
  intro i acc h
  simp [h]

/-- What a pass computes for a node, given what it computes for earlier ones. -/
theorem fold_getD (i : Nat) (hi : i < p.nodes.size) :
    (p.fold step).getD i default = step p.nodes[i].op
      (p.nodes[i].args.map fun a => if a < i then (p.fold step).getD a default else default) := by
  -- After `k` nodes, the entries so far satisfy the equation.
  have key : ∀ (j : Nat) (hj : j < p.nodes.size), j < (p.fold step).size →
      (p.fold step).getD j default = step p.nodes[j].op
        (p.nodes[j].args.map fun a => if a < j then (p.fold step).getD a default else default) := by
    unfold fold
    refine Array.foldl_induction
      (motive := fun k (acc : Array α) => acc.size = k ∧ ∀ (j : Nat) (hj : j < p.nodes.size),
        j < acc.size → acc.getD j default = step p.nodes[j].op
          (p.nodes[j].args.map fun a => if a < j then acc.getD a default else default))
      (by simp) ?_ |>.2
    rintro ⟨k, hk⟩ acc ⟨hsize, hacc⟩
    refine ⟨by simp [hsize], fun j hj hlt => ?_⟩
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push] at hacc ⊢
    simp only [Array.size_push] at hlt
    by_cases hjk : j = acc.size
    · subst hjk
      simp only [↓reduceIte, Option.getD_some, Fin.getElem_fin]
      subst hsize
      congr 2
      funext a
      by_cases ha : a < acc.size
      · simp [ha, Nat.ne_of_lt ha]
      · simp [ha]
    · have hj' : j < acc.size := by omega
      simp only [hjk, ↓reduceIte]
      rw [hacc j hj hj']
      congr 2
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

theorem lift_eq_some {α : Type u} {f : List α → Option α} {args : List (Option α)} {r : α}
    (h : lift f args = some r) : ∃ as : List α, args = as.map some ∧ f as = some r := by
  unfold lift at h
  obtain ⟨as, has, hf⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨as, ?_, hf⟩
  clear h hf
  induction args generalizing as with
  | nil => simp at has; simp [has]
  | cons a args ih =>
    simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at has
    obtain ⟨x, hx, xs, hxs, rfl⟩ := has
    simp [hx, ih xs hxs]

theorem exists_of_mem {α : Type u} {β : Type v} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, by simp, h⟩
    · obtain ⟨b, hb, h⟩ := ih a ha
      exact ⟨b, by simp [hb], h⟩

/-- If a pass that can fail succeeds at a node, then it succeeds at the arguments,
which are earlier nodes. -/
theorem fold_lift {α : Type u} (p : Problem) (f : Op → List α → Option α) {i : Nat} {r : α}
    (h : (p.fold fun op => lift (f op)).getD i none = some r) :
    ∃ (hi : i < p.nodes.size) (as : List α), f p.nodes[i].op as = some r ∧
      List.Forall₂ (fun a x => a < i ∧ (p.fold fun op => lift (f op)).getD a none = some x)
        p.nodes[i].args as := by
  have hi : i < p.nodes.size := by
    refine Decidable.byContradiction fun hi => ?_
    have := fold_getD_of_le p (fun op => lift (f op)) i (Nat.le_of_not_lt hi)
    rw [show (default : Option α) = none from rfl] at this
    simp [this] at h
  refine ⟨hi, ?_⟩
  have heq := fold_getD p (fun op => lift (f op)) i hi
  rw [show (default : Option α) = none from rfl] at heq
  rw [heq] at h
  obtain ⟨as, hargs, hf⟩ := lift_eq_some h
  refine ⟨as, hf, ?_⟩
  clear hf h heq
  generalize p.nodes[i].args = args at hargs
  induction args generalizing as with
  | nil => cases as with
    | nil => exact .nil
    | cons => simp at hargs
  | cons a args ih => cases as with
    | nil => simp at hargs
    | cons x as =>
      simp only [List.map_cons, List.cons.injEq] at hargs
      refine .cons ?_ (ih as hargs.2)
      by_cases ha : a < i
      · exact ⟨ha, by simpa [ha] using hargs.1⟩
      · simp [ha] at hargs

/-! ## Sorts -/

/-- The sort of a node, if it is well-sorted. -/
def sortOf (p : Problem) (i : Nat) : Option Srt := p.sorts.getD i none

theorem sortOf_node {p : Problem} {i : Nat} {s : Srt} (h : p.sortOf i = some s) :
    ∃ (hi : i < p.nodes.size) (ss : List Srt), p.nodes[i].op.sort ss = some s ∧
      List.Forall₂ (fun a t => a < i ∧ p.sortOf a = some t) p.nodes[i].args ss :=
  fold_lift p Op.sort h

/-- The value of a node in a model, if it can be computed. -/
def valueOf (p : Problem) (m : Model) (i : Nat) : Option Val := (p.values m).getD i none

theorem valueOf_node {p : Problem} {m : Model} {i : Nat} {v : Val} (h : p.valueOf m i = some v) :
    ∃ (hi : i < p.nodes.size) (vs : List Val), p.nodes[i].op.eval m vs = some v ∧
      List.Forall₂ (fun a u => a < i ∧ p.valueOf m a = some u) p.nodes[i].args vs :=
  fold_lift p (Op.eval m) h

theorem holds_iff {p : Problem} {m : Model} :
    p.holds m = true ↔ m.proper = true ∧ ∀ a ∈ p.asserts, p.valueOf m a = some (.bool true) := by
  simp only [holds, valueOf, Bool.and_eq_true, Array.all_eq_true', beq_iff_eq]

variable {p : Problem} (hp : p.wellFormed = true)
include hp

theorem exists_sortOf {i : Nat} (hi : i < p.nodes.size) : ∃ s, p.sortOf i = some s := by
  simp only [wellFormed, Bool.and_eq_true, Array.all_eq_true] at hp
  have h : i < p.sorts.size := by rw [sorts, size_fold]; exact hi
  have := hp.1 i h
  exact Option.isSome_iff_exists.1 (by simpa [sortOf, h] using this)

theorem sortOf_assert {a : Nat} (ha : a ∈ p.asserts) : p.sortOf a = some .bool := by
  simp only [wellFormed, Bool.and_eq_true, Array.all_eq_true'] at hp
  simpa [sortOf] using hp.2 a ha

end Problem

end Eremos
