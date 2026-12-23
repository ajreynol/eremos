import Cpc.Proofs.ModelEval
import EremosProofs.Meaning
import EremosProofs.Problem
import EremosProofs.Value

/-!
# The values of a problem's terms

`p.den M i` is the value that Logos gives the node `i` in the model `M`. These are
the facts about it that the proof of an engine starts from:

* `Problem.spec`: what the operator says about the value and the arguments' values.
* `Problem.typeof_den`: the value has the node's sort.

`Op.Spec` describes each operator once, so a proof about an engine is a case
analysis of it, and does not unfold Logos's evaluator.

Values here are Logos's own, and not `Val`, because a sort can have values that no
program can compute with.
-/

namespace Eremos

open Smtm SmtEval

/-- What an operator says about the values of its arguments and its result. -/
inductive Op.Spec : Op → List SmtValue → SmtValue → Prop
  | const {x s v} (h : __smtx_typeof_value v = Srt.toSmt s) : Spec (.const x s) [] v
  | bool {b} : Spec (.bool b) [] (.Boolean b)
  | int {n} : Spec (.int n) [] (.Numeral n)
  | not {x} : Spec .not [.Boolean x] (.Boolean !x)
  | and {x y} : Spec .and [.Boolean x, .Boolean y] (.Boolean (x && y))
  | or {x y} : Spec .or [.Boolean x, .Boolean y] (.Boolean (x || y))
  | eq {u v} {b : Bool} (h : __smtx_typeof_value u = __smtx_typeof_value v) (hb : b = true ↔ u = v) :
      Spec .eq [u, v] (.Boolean b)
  | ite {c u v} (h : __smtx_typeof_value u = __smtx_typeof_value v) :
      Spec .ite [.Boolean c, u, v] (if c then u else v)
  | add {x y} : Spec .add [.Numeral x, .Numeral y] (.Numeral (x + y))
  | mul {x y} : Spec .mul [.Numeral x, .Numeral y] (.Numeral (x * y))
  | le {x y} : Spec .le [.Numeral x, .Numeral y] (.Boolean (decide (x ≤ y)))
  | div {x k} (hk : k ≠ 0) : Spec (.div k) [.Numeral x] (.Numeral (x / k))
  | mod {x k} (hk : k ≠ 0) : Spec (.mod k) [.Numeral x] (.Numeral (x % k))

/-- No sort of Eremos is the type of regular expressions, on which Logos defines
equality differently. -/
theorem Srt.toSmt_ne_regLan (s : Srt) : s.toSmt ≠ .RegLan := by cases s <;> simp [toSmt]

/-- A constant of any sort of Eremos has a value of that sort. -/
theorem Srt.type_wf (s : Srt) : __smtx_type_wf s.toSmt = true := by cases s <;> decide +kernel

/-- The value of an application meets the specification of its operator, if the
values of the arguments have the right sorts. -/
theorem Op.spec_toSmt {M : SmtModel} (hM : model_wf M) {op : Op} {ss : List Srt} {s : Srt}
    (hs : op.sort ss = some s) {ts : List SmtTerm}
    (hts : List.Forall₂ (fun t s => __smtx_typeof_value (__smtx_model_eval M t) = Srt.toSmt s) ts ss) :
    op.Spec (ts.map (__smtx_model_eval M)) (__smtx_model_eval M (op.toSmt ts)) := by
  unfold Op.sort at hs
  split at hs
  -- Constants and literals.
  · cases hts
    refine .const ?_
    simp only [Op.toSmt, __smtx_model_eval]
    exact hM.1 false _ _ (Srt.type_wf _)
  · cases hts; simpa [Op.toSmt, __smtx_model_eval] using Spec.bool
  · cases hts; simpa [Op.toSmt, __smtx_model_eval] using Spec.int
  -- Boolean operators.
  · obtain _ | ⟨ha, _ | _⟩ := hts
    obtain ⟨x, hx⟩ := eq_boolean_of_typeof ha
    simpa [Op.toSmt, __smtx_model_eval, hx, __smtx_model_eval_not, native_not] using Spec.not
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    obtain ⟨x, hx⟩ := eq_boolean_of_typeof ha
    obtain ⟨y, hy⟩ := eq_boolean_of_typeof hb
    simpa [Op.toSmt, __smtx_model_eval, hx, hy, __smtx_model_eval_and, SmtEval.native_and]
      using Spec.and
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    obtain ⟨x, hx⟩ := eq_boolean_of_typeof ha
    obtain ⟨y, hy⟩ := eq_boolean_of_typeof hb
    simpa [Op.toSmt, __smtx_model_eval, hx, hy, __smtx_model_eval_or, SmtEval.native_or]
      using Spec.or
  -- Operators on any sort.
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    split at hs
    · next hst =>
      subst hst
      simp only [Op.toSmt, List.map_cons, List.map_nil, __smtx_model_eval]
      unfold __smtx_model_eval_eq
      split
      · next h _ =>
        rw [h, __smtx_typeof_value] at ha
        exact absurd ha.symm (Srt.toSmt_ne_regLan _)
      · exact .eq (ha.trans hb.symm) (by simp [native_veq])
    · simp at hs
  · obtain _ | ⟨hc, _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩⟩ := hts
    split at hs
    · next hst =>
      subst hst
      obtain ⟨c, hc⟩ := eq_boolean_of_typeof hc
      have := Spec.ite (c := c) (ha.trans hb.symm)
      cases c <;> simpa [Op.toSmt, __smtx_model_eval, hc, __smtx_model_eval_ite] using this
    · simp at hs
  -- Integers.
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    obtain ⟨x, hx⟩ := eq_numeral_of_typeof ha
    obtain ⟨y, hy⟩ := eq_numeral_of_typeof hb
    simpa [Op.toSmt, __smtx_model_eval, hx, hy, __smtx_model_eval_plus, native_zplus]
      using Spec.add
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    obtain ⟨x, hx⟩ := eq_numeral_of_typeof ha
    obtain ⟨y, hy⟩ := eq_numeral_of_typeof hb
    simpa [Op.toSmt, __smtx_model_eval, hx, hy, __smtx_model_eval_mult, native_zmult]
      using Spec.mul
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    obtain ⟨x, hx⟩ := eq_numeral_of_typeof ha
    obtain ⟨y, hy⟩ := eq_numeral_of_typeof hb
    simpa [Op.toSmt, __smtx_model_eval, hx, hy, __smtx_model_eval_leq, native_zleq]
      using Spec.le
  · obtain _ | ⟨ha, _ | _⟩ := hts
    split at hs
    · simp at hs
    · next hk =>
      obtain ⟨x, hx⟩ := eq_numeral_of_typeof ha
      simpa [Op.toSmt, __smtx_model_eval, hx, __smtx_model_eval_eq, native_veq, hk,
        __smtx_model_eval_ite, __smtx_model_eval_div_total, native_div_total] using Spec.div hk
  · obtain _ | ⟨ha, _ | _⟩ := hts
    split at hs
    · simp at hs
    · next hk =>
      obtain ⟨x, hx⟩ := eq_numeral_of_typeof ha
      simpa [Op.toSmt, __smtx_model_eval, hx, __smtx_model_eval_eq, native_veq, hk,
        __smtx_model_eval_ite, __smtx_model_eval_mod_total, native_mod_total] using Spec.mod hk
  · simp at hs

/-- The result has the sort that the operator gives it. -/
theorem Op.Spec.typeof {op : Op} {us : List SmtValue} {v : SmtValue} (h : op.Spec us v)
    {ss : List Srt} {s : Srt} (hs : op.sort ss = some s)
    (hus : List.Forall₂ (fun u s => __smtx_typeof_value u = Srt.toSmt s) us ss) :
    __smtx_typeof_value v = s.toSmt := by
  cases h with
  | ite h =>
    obtain _ | ⟨_, _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩⟩ := hus
    rename_i sa sb
    have hs : sb = s := by
      unfold Op.sort at hs
      split at hs <;> simp_all
    subst hs
    split
    · exact h.trans hb
    · exact hb
  | _ =>
    unfold Op.sort at hs
    split at hs <;> simp at hs <;> obtain ⟨_, rfl⟩ := hs <;>
      simp_all [__smtx_typeof_value, Srt.toSmt]

namespace Problem

/-- The value of a node in a model of Logos. -/
noncomputable def den (p : Problem) (M : SmtModel) (i : Nat) : SmtValue :=
  __smtx_model_eval M (p.term i)

variable {p : Problem} (hp : p.wellFormed = true) {M : SmtModel} (hM : model_wf M)
include hp hM

omit hp hM in
/-- The term for a node is its operator applied to the terms for its arguments. -/
theorem term_node {i : Nat} (hi : i < p.nodes.size) (hlt : ∀ a ∈ p.nodes[i].args, a < i) :
    p.term i = p.nodes[i].op.toSmt (p.nodes[i].args.map p.term) := by
  rw [term, terms, fold_getD _ _ _ hi]
  congr 1
  exact List.map_congr_left fun a ha => by simp [hlt a ha, term, terms]

omit hp in
private theorem spec_and_typeof (i : Nat) (s : Srt) (h : p.sortOf i = some s) :
    ∃ hi : i < p.nodes.size, p.nodes[i].op.Spec (p.nodes[i].args.map (p.den M)) (p.den M i) ∧
      __smtx_typeof_value (p.den M i) = s.toSmt := by
  induction i using Nat.strongRecOn generalizing s with
  | ind i ih =>
    obtain ⟨hi, ss, hs, hargs⟩ := sortOf_node h
    have hlt : ∀ a ∈ p.nodes[i].args, a < i := by
      intro a ha
      obtain ⟨_, _, h⟩ := exists_of_mem hargs a ha
      exact h.1
    have htyped : List.Forall₂ (fun a s => __smtx_typeof_value (p.den M a) = Srt.toSmt s)
        p.nodes[i].args ss :=
      hargs.imp fun a t h => (ih a h.1 t h.2).2.2
    have hspec := Op.spec_toSmt hM hs (ts := p.nodes[i].args.map p.term)
      (List.forall₂_map_left_iff.2 htyped)
    rw [← term_node hi hlt, List.map_map] at hspec
    exact ⟨hi, hspec, hspec.typeof hs (List.forall₂_map_left_iff.2 htyped)⟩

omit hp in
/-- The value of a node has the node's sort. -/
theorem typeof_den {i : Nat} {s : Srt} (h : p.sortOf i = some s) :
    __smtx_typeof_value (p.den M i) = s.toSmt :=
  (spec_and_typeof hM i s h).2.2

/-- The value of a node meets the specification of its operator. -/
theorem spec {i : Nat} (hi : i < p.nodes.size) :
    p.nodes[i].op.Spec (p.nodes[i].args.map (p.den M)) (p.den M i) := by
  obtain ⟨s, hs⟩ := exists_sortOf hp hi
  exact (spec_and_typeof hM i s hs).2.1

end Problem

end Eremos
