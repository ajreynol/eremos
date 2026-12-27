import Eremos.Rewrite
import EremosProofs.Bridge
import EremosProofs.Linear
import EremosProofs.Quantifier

/-!
# Prepared problems say the same

The value of a bit-vector is the sum of its bits, so every node keeps its value if `Problem.recognize`
replaces such sums. With `Problem.restrict`, the nodes that the assertions need keep theirs.
-/

namespace Eremos

open Smtm SmtEval

theorem spec_extract {h l : Nat} {us : List SmtValue} {r : SmtValue} (hs : Op.Spec (.extract h l) us r) :
    ∃ w x, us = [wordValue w x] ∧ r = wordValue (h + 1 - l) (x / 2 ^ l % 2 ^ (h + 1 - l)) := by
  cases hs with | extract _ _ _ => exact ⟨_, _, rfl, rfl⟩

/-- A binder has the same value for two bodies that have the same one for every value of the variable. -/
theorem eval_binder_congr_ranges {M : SmtModel} {op : Op} {x : Nat × Srt} (hop : op.binds = some x)
    {t u : SmtTerm} (h : ∀ v, Ranges M x.2.toSmt v →
      __smtx_model_eval (push M x v) t = __smtx_model_eval (push M x v) u) :
    __smtx_model_eval M (op.toSmt [t]) = __smtx_model_eval M (op.toSmt [u]) := by
  cases op <;> simp only [Op.binds, Option.some.injEq, reduceCtorEq] at hop
  · next l s =>
    subst hop
    have h : ∀ v, Ranges M s.toSmt v → __smtx_model_eval (native_model_push M (boundName l) s.toSmt v) t =
      __smtx_model_eval (native_model_push M (boundName l) s.toSmt v) u := h
    simp only [Op.toSmt]
    obtain ⟨⟨b, hb⟩, ht⟩ := eval_forall M (boundName l) s.toSmt t
    obtain ⟨⟨c, hc⟩, hu⟩ := eval_forall M (boundName l) s.toSmt u
    have : b = true ↔ c = true := by
      rw [hb, SmtValue.Boolean.injEq] at ht
      rw [hc, SmtValue.Boolean.injEq] at hu
      rw [ht, hu]
      exact forall₂_congr fun v hv => by rw [h v hv]
    rw [hb, hc]
    cases b <;> cases c <;> simp_all
  · next l s =>
    subst hop
    have h : ∀ v, Ranges M s.toSmt v → __smtx_model_eval (native_model_push M (boundName l) s.toSmt v) t =
      __smtx_model_eval (native_model_push M (boundName l) s.toSmt v) u := h
    simp only [Op.toSmt, eval_choice, __smtx_model_eval]
    congr 1
    funext v
    refine propext (and_congr_right fun h1 => and_congr_right fun h2 => ?_)
    rw [h v ⟨h1, h2⟩]

namespace Problem

section

variable {p : Problem} (hp : p.wellFormed = true) {M : SmtModel} (hM : model_wf M)
include hp hM

/-- What the specification says about a node that is known. -/
theorem spec_of_getElem? {i : Nat} {n : Node} (h : p.nodes[i]? = some n) :
    n.op.Spec (n.args.map (p.den M)) (p.den M i) := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 h
  exact spec hp hM hi

theorem den_int {i : Nat} {k : Int} (h : p.nodes[i]? = some ⟨.int k, []⟩) : p.den M i = .Numeral k :=
  spec_int (spec_of_getElem? hp hM h)

theorem den_isBit {a i j w x : Nat} (h : p.isBit a i j = true) (ha : p.den M a = wordValue w x) :
    p.den M i = .Numeral (2 ^ j * (x.testBit j).toNat : Nat) := by
  unfold isBit at h
  split at h
  · next c y z hi =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hy, hz⟩, h⟩ := h
    split at h
    · next e o hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨b, u, v, hus, hr⟩ := spec_ite (spec_of_getElem? hp hM hi)
      obtain ⟨u', v', b', hus', hr', hb⟩ := spec_eq (spec_of_getElem? hp hM hc)
      obtain ⟨w', x', hx, he⟩ := spec_extract (spec_of_getElem? hp hM h.1)
      have ho := (spec_word (spec_of_getElem? hp hM h.2)).1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus hus' hx
      obtain ⟨hcb, rfl, rfl⟩ := hus
      obtain ⟨rfl, rfl⟩ := hus'
      rw [ha] at hx
      obtain ⟨rfl, rfl⟩ := wordValue_inj hx
      rw [hr, den_int hp hM hy, den_int hp hM hz]
      rw [hcb, SmtValue.Boolean.injEq] at hr'
      subst hr'
      rw [he, ho] at hb
      have hbit : b = true ↔ x.testBit j = false := by
        rw [hb, Nat.testBit_eq_decide_div_mod_eq]
        constructor
        · intro h
          have := (wordValue_inj h).2
          simp_all
        · intro h
          have : x / 2 ^ j % 2 = 0 := by simp at h; omega
          simp [this]
      cases hx : x.testBit j <;> cases b <;> simp_all
    · simp at h
  · simp at h

theorem den_isSumOfBits {a w x : Nat} (ha : p.den M a = wordValue w x) : ∀ {i j : Nat},
    p.isSumOfBits a i j = true → p.den M i = .Numeral (x % 2 ^ (j + 1) : Nat)
  | i, 0, h => by
    rw [den_isBit hp hM h ha, Nat.toNat_testBit]
    simp
  | i, j + 1, h => by
    unfold isSumOfBits at h
    split at h
    · next y z hi =>
      rw [Bool.and_eq_true] at h
      obtain ⟨m, n, hus, hr⟩ := spec_add (spec_of_getElem? hp hM hi)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
      rw [den_isBit hp hM h.1 ha, den_isSumOfBits ha h.2] at hus
      obtain ⟨h1, h2⟩ := hus
      cases h1; cases h2
      rw [hr, Nat.mod_pow_succ (k := j + 1), Nat.toNat_testBit, Int.natCast_add]
    · simp at h

theorem den_summedWord {i a : Nat} (hi : i < p.nodes.size)
    (h : p.summedWord p.sorts p.nodes[i] = some a) :
    ∃ w x : Nat, p.den M a = wordValue w x ∧ p.den M i = .Numeral x := by
  have hn : p.nodes[i]? = some p.nodes[i] := Array.getElem?_eq_getElem hi
  revert h hn
  generalize p.nodes[i] = n
  intro h hn
  unfold summedWord at h
  split at h
  · next y z =>
    rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, -, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, -, h⟩ := h
      split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨m, -, h⟩ := h
        split at h
        · next j _ b =>
          split at h
          · next hc =>
            cases h
            have h := hc
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨hsort, hbit⟩, hsum⟩ := h
            obtain ⟨x, hx, ha⟩ := eq_wordValue_of_typeof (p.typeof_den hM (i := a) (s := .word (j + 2)) hsort)
            refine ⟨_, x, ha, ?_⟩
            have : p.isSumOfBits a i (j + 1) = true := by
              unfold isSumOfBits
              rw [hn]
              simp [hbit, hsum]
            rw [den_isSumOfBits hp hM ha this, Nat.mod_eq_of_lt hx]
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

end

theorem size_recognize (p : Problem) : p.recognize.nodes.size = p.nodes.size := by simp [recognize]

/-- Every node keeps its value. -/
theorem den_recognize {p : Problem} (hp : p.wellFormed = true) (hq : p.recognize.wellFormed = true)
    {i : Nat} (hi : i < p.nodes.size) : ∀ {M : SmtModel}, model_wf M → p.recognize.den M i = p.den M i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro M hM
    have hi' : i < p.recognize.nodes.size := by rwa [size_recognize]
    have hlt := args_lt hq hi'
    have hnode : p.recognize.nodes[i] = match p.summedWord p.sorts p.nodes[i] with
        | some a => ⟨.wordToInt, [a]⟩
        | none => p.nodes[i] := by
      simp only [recognize, Array.getElem_map]
      rfl
    split at hnode
    · next a ha =>
      obtain ⟨w, x, hx, hsum⟩ := den_summedWord hp hM hi ha
      have hs := spec hq hM hi'
      rw [hnode] at hs hlt
      obtain ⟨w', x', -, hus, hr⟩ := spec_wordToInt hs
      have hai : a < i := hlt a (by simp)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
      rw [ih a hai (by omega) hM, hx] at hus
      rw [hr, hsum, (wordValue_inj hus).2]
    · rw [den_node hq hi', den_node hp hi, hnode]
      rw [hnode] at hlt
      cases hb : p.nodes[i].op.binds with
      | none =>
        refine Op.eval_congr (.refl M) hb (.inl rfl) ?_
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun a ha => ih a (hlt a ha) (by have := hlt a ha; omega) hM
      | some x =>
        obtain ⟨a, ha, hai, -⟩ := binder_args hp hi hb
        rw [ha]
        exact eval_binder_congr_ranges hb fun v hv => ih a hai (by omega) (push_wf hM hv)

/-- The assertions say the same. -/
theorem true_recognize {p : Problem} (hp : p.wellFormed = true) (hq : p.recognize.wellFormed = true)
    {M : SmtModel} (hM : model_wf M) : p.recognize.True M ↔ p.True M := by
  unfold Problem.True
  refine forall₂_congr fun a ha => ?_
  obtain ⟨hi, _⟩ := sortOf_node (sortOf_assert hp (a := a) ha)
  rw [den_recognize hp hq hi hM]

/-- The nodes that are kept have the same value if their arguments are kept too. -/
theorem den_restrict {p : Problem} (hp : p.wellFormed = true) {used : Array Bool}
    (hq : (p.restrict used).wellFormed = true) (hclosed : p.isClosed used = true) {i : Nat}
    (hi : i < p.nodes.size) (hused : used.getD i false = true) :
    ∀ {M : SmtModel}, (p.restrict used).den M i = p.den M i := by
  simp only [isClosed, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hclosed
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro M
    have hi' : i < (p.restrict used).nodes.size := by simpa [restrict] using hi
    have hnode : (p.restrict used).nodes[i] = p.nodes[i] := by
      simp only [restrict, Array.getElem_mapIdx, hused, ite_true]
    have hargs : ∀ a ∈ p.nodes[i].args, used.getD a false = true := by
      have := hclosed.2 i hi
      simpa [hused, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] using this
    have hlt := args_lt hp hi
    rw [den_node hq hi', den_node hp hi, hnode]
    cases hb : p.nodes[i].op.binds with
    | none =>
      refine Op.eval_congr (.refl M) hb (.inl rfl) ?_
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun a ha => ih a (hlt a ha) (by have := hlt a ha; omega) (hargs a ha)
    | some x =>
      obtain ⟨a, ha, hai, -⟩ := binder_args hp hi hb
      rw [ha]
      exact eval_binder_congr (.refl M) hb fun v => ih a hai (by omega) (hargs a (by simp [ha]))

theorem true_restrict {p : Problem} (hp : p.wellFormed = true) {used : Array Bool}
    (hq : (p.restrict used).wellFormed = true) (hclosed : p.isClosed used = true) {M : SmtModel} :
    (p.restrict used).True M ↔ p.True M := by
  unfold Problem.True
  refine forall₂_congr fun a ha => ?_
  obtain ⟨hi, _⟩ := sortOf_node (sortOf_assert hp (a := a) ha)
  have hused : used.getD a false = true := by
    simp only [isClosed, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at hclosed
    exact hclosed.1 a ha
  rw [den_restrict hp hq hclosed hi hused]

end Problem

end Eremos
