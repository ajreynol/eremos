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
  | apply {f ps s us v} (h : __smtx_typeof_value v = Srt.toSmt s) : Spec (.apply f ps s) us v
  | var {l s v} (h : __smtx_typeof_value v = Srt.toSmt s) : Spec (.var l s) [] v
  -- What a binder says is about other values of the variable: see `Quantifier.lean`.
  | forall {l s us b} : Spec (.forall l s) us (.Boolean b)
  | witness {l s us v} (h : __smtx_typeof_value v = Srt.toSmt s) : Spec (.witness l s) us v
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
  | word {w n} (h : n < 2 ^ w) : Spec (.word w n) [] (wordValue w n)
  | wordUnary {f w x} (hx : x < 2 ^ w) :
      Spec (.wordUnary f w) [wordValue w x] (wordValue w (f.apply w x % 2 ^ w))
  | wordBinary {f w x y} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
      Spec (.wordBinary f w) [wordValue w x, wordValue w y]
        (wordValue w (f.apply w x y % 2 ^ w))
  | wordLt {w x y} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
      Spec .wordLt [wordValue w x, wordValue w y] (.Boolean (decide (x < y)))
  | concat {u w x y} (hx : x < 2 ^ u) (hy : y < 2 ^ w) :
      Spec (.concat w) [wordValue u x, wordValue w y]
        (wordValue (u + w) ((x * 2 ^ w + y) % 2 ^ (u + w)))
  | extract {w h l x} (hl : l ≤ h) (hh : h < w) (hx : x < 2 ^ w) :
      Spec (.extract h l) [wordValue w x]
        (wordValue (h + 1 - l) (x / 2 ^ l % 2 ^ (h + 1 - l)))
  | zeroExtend {w k x} (hx : x < 2 ^ w) :
      Spec (.zeroExtend k) [wordValue w x] (wordValue (k + w) (x % 2 ^ (k + w)))
  | signExtend {w k x} (hx : x < 2 ^ w) :
      Spec (.signExtend w k) [wordValue w x]
        (wordValue (k + w) (Eremos.signExtend w k x % 2 ^ (k + w)))
  | wordToInt {w x} (hx : x < 2 ^ w) : Spec .wordToInt [wordValue w x] (.Numeral x)
  | intToWord {w} {x : Int} :
      Spec (.intToWord w) [.Numeral x] (wordValue w (x % (2 ^ w : Nat)).toNat)

/-- No sort of Eremos is the type of regular expressions, on which Logos defines
equality differently. -/
theorem Srt.toSmt_ne_regLan (s : Srt) : s.toSmt ≠ .RegLan := by cases s <;> simp [toSmt]

/-- A constant of any sort of Eremos has a value of that sort. -/
theorem Srt.type_wf (s : Srt) : __smtx_type_wf s.toSmt = true := by
  cases s with
  | word _ | declared _ =>
    simp [toSmt, __smtx_type_wf, __smtx_type_wf_component, SmtEval.native_and,
      __smtx_type_wf_rec, __smtx_inhabited_type]
  | _ => decide +kernel

/-- A sort of Eremos can be the type of a parameter. -/
theorem Srt.type_wf_component (s : Srt) : __smtx_type_wf_component s.toSmt = true := by
  have h := s.type_wf
  cases s <;> simpa only [toSmt, __smtx_type_wf] using h

theorem functionType_wf (ps : List Srt) (s : Srt) : __smtx_type_wf (functionType ps s) = true := by
  induction ps with
  | nil => exact s.type_wf
  | cons p ps ih =>
    simp only [functionType, List.foldr_cons, __smtx_type_wf, SmtEval.native_and, Bool.and_eq_true]
    exact ⟨p.type_wf_component, ih⟩

/-- Applying a term that is not a selector or a tester applies its value. -/
theorem eval_apply {M : SmtModel} {f x : SmtTerm} (hsel : ∀ s d i j, f ≠ .DtSel s d i j)
    (htest : ∀ s d i, f ≠ .DtTester s d i) : __smtx_model_eval M (.Apply f x) =
      __smtx_model_eval_apply M (__smtx_model_eval M f) (__smtx_model_eval M x) := by
  cases f <;> first
    | exact absurd rfl (hsel _ _ _ _)
    | exact absurd rfl (htest _ _ _)
    | simp only [__smtx_model_eval]

/-- A value that a variable of type `T` ranges over. -/
def Ranges (M : SmtModel) (T : SmtType) (v : SmtValue) : Prop :=
  __smtx_typeof_value v = T ∧ __smtx_value_canonical M.usortDom v = true

/-- A function applied to arguments of the right sorts has a value of its result's sort. -/
theorem application_ranges {M : SmtModel} (hM : model_wf M) {s : Srt} : ∀ {ps : List Srt}
    {f : SmtTerm} {ts : List SmtTerm}, (∀ s d i j, f ≠ .DtSel s d i j) →
    (∀ s d i, f ≠ .DtTester s d i) → Ranges M (functionType ps s) (__smtx_model_eval M f) →
    List.Forall₂ (fun t s => __smtx_typeof_value (__smtx_model_eval M t) = Srt.toSmt s) ts ps →
    Ranges M s.toSmt (__smtx_model_eval M (ts.foldl .Apply f))
  | [], _, _, _, _, hf, .nil => hf
  | p :: ps, f, t :: ts, hsel, htest, hf, .cons ht hts => by
    refine application_ranges hM (ps := ps) (f := .Apply f t) (by simp) (by simp) ?_ hts
    obtain ⟨e, he⟩ := eq_fun_of_typeof hf.1
    rw [eval_apply hsel htest, he]
    have hvalue : __smtx_model_eval M t ≠ .NotValue := by
      intro h
      cases p <;> simp [h, __smtx_typeof_value, Srt.toSmt] at ht
    have := hM.2.2.1 e _ _ _ (functionType_wf (p :: ps) s) ht
    unfold __smtx_model_eval_apply
    split
    · next h => exact absurd h hvalue
    · next h _ => simp at h
    · next h _ => simp at h
    · next h _ =>
      simp only [SmtValue.Fun.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact this
    · next h _ => exact absurd rfl (h _ _ _)

open Classical in
/-- What Logos's `choice` picks. -/
noncomputable def pick (P Q : SmtValue → Prop) : SmtValue :=
  if h : ∃ v, P v then h.choose else if h : ∃ v, Q v then h.choose else .NotValue

theorem eval_choice (M : SmtModel) (n : native_String) (T : SmtType) (t : SmtTerm) :
    __smtx_model_eval M (.choice n T t) = pick
      (fun v => __smtx_typeof_value v = T ∧ __smtx_value_canonical M.usortDom v = true ∧
        __smtx_model_eval (native_model_push M n T v) t = .Boolean true)
      (fun v => __smtx_typeof_value v = T ∧ __smtx_value_canonical M.usortDom v = true) := by
  simp only [__smtx_model_eval]
  rfl

theorem pick_ranges {M : SmtModel} (hM : model_wf M) (s : Srt) (P : SmtValue → Prop) :
    Ranges M s.toSmt (pick (fun v => __smtx_typeof_value v = s.toSmt ∧
        __smtx_value_canonical M.usortDom v = true ∧ P v)
      (fun v => __smtx_typeof_value v = s.toSmt ∧ __smtx_value_canonical M.usortDom v = true)) := by
  unfold pick
  split
  · next h => exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
  · split
    · next h => exact h.choose_spec
    · next h =>
      exact absurd ⟨_, hM.1 true [] _ s.type_wf, hM.2.1 true [] _ s.type_wf⟩ h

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
  · split at hs
    · next h =>
      obtain ⟨_, rfl⟩ := h
      refine .apply (application_ranges hM (by simp) (by simp) ?_ hts).1
      simp only [__smtx_model_eval]
      exact ⟨hM.1 false _ _ (functionType_wf _ _), hM.2.1 false _ _ (functionType_wf _ _)⟩
    · simp at hs
  · cases hts
    refine .var ?_
    simp only [Op.toSmt, __smtx_model_eval]
    exact hM.1 true _ _ (Srt.type_wf _)
  · obtain _ | ⟨_, _ | _⟩ := hts
    simp only [Op.toSmt, __smtx_model_eval]
    split <;> exact .forall
  · obtain _ | ⟨_, _ | _⟩ := hts
    refine .witness ?_
    simp only [Op.toSmt, eval_choice]
    exact (pick_ranges hM _ _).1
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
  -- Bit-vectors.
  · cases hts
    split at hs
    · next hn => exact .word hn
    · simp at hs
  · obtain _ | ⟨ha, _ | _⟩ := hts
    split at hs
    · next hv =>
      subst hv
      obtain ⟨x, hx, ha⟩ := eq_wordValue_of_typeof ha
      simpa only [Op.toSmt, List.map, WordUnary.eval_toSmt _ hx ha, ha] using Spec.wordUnary hx
    · simp at hs
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    split at hs
    · next hv =>
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨x, hx, ha⟩ := eq_wordValue_of_typeof ha
      obtain ⟨y, hy, hb⟩ := eq_wordValue_of_typeof hb
      simpa only [Op.toSmt, List.map, WordBinary.eval_toSmt _ hx hy ha hb, ha, hb]
        using Spec.wordBinary hx hy
    · simp at hs
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    split at hs
    · next hv =>
      subst hv
      obtain ⟨x, hx, ha⟩ := eq_wordValue_of_typeof ha
      obtain ⟨y, hy, hb⟩ := eq_wordValue_of_typeof hb
      simpa only [Op.toSmt, List.map, eval_wordLt ha hb, ha, hb] using Spec.wordLt hx hy
    · simp at hs
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    split at hs
    · next hv =>
      subst hv
      obtain ⟨x, hx, ha⟩ := eq_wordValue_of_typeof ha
      obtain ⟨y, hy, hb⟩ := eq_wordValue_of_typeof hb
      simpa only [Op.toSmt, List.map, eval_concat ha hb, ha, hb] using Spec.concat hx hy
    · simp at hs
  · obtain _ | ⟨ha, _ | _⟩ := hts
    split at hs
    · next hv =>
      obtain ⟨x, hx, ha⟩ := eq_wordValue_of_typeof ha
      simpa only [Op.toSmt, List.map, eval_extract hv.1 ha, ha] using Spec.extract hv.1 hv.2 hx
    · simp at hs
  · obtain _ | ⟨ha, _ | _⟩ := hts
    obtain ⟨x, hx, ha⟩ := eq_wordValue_of_typeof ha
    simpa only [Op.toSmt, List.map, eval_zeroExtend hx ha, ha] using Spec.zeroExtend hx
  · obtain _ | ⟨ha, _ | _⟩ := hts
    split at hs
    · next hv =>
      subst hv
      obtain ⟨x, hx, ha⟩ := eq_wordValue_of_typeof ha
      simpa only [Op.toSmt, List.map, eval_signExtend hx ha, ha] using Spec.signExtend hx
    · simp at hs
  · obtain _ | ⟨ha, _ | _⟩ := hts
    obtain ⟨x, hx, ha⟩ := eq_wordValue_of_typeof ha
    simpa only [Op.toSmt, List.map, eval_wordToInt ha, ha] using Spec.wordToInt hx
  · obtain _ | ⟨ha, _ | _⟩ := hts
    obtain ⟨x, ha⟩ := eq_numeral_of_typeof ha
    simpa only [Op.toSmt, List.map, eval_intToWord ha, ha] using Spec.intToWord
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
  | word hn =>
    rw [typeof_wordValue hn]
    unfold Op.sort at hs
    split at hs <;> simp at hs <;> obtain ⟨_, rfl⟩ := hs <;> simp_all [Srt.toSmt]
  | wordUnary hx | extract _ _ hx | signExtend hx | zeroExtend hx =>
    obtain _ | ⟨ha, _ | _⟩ := hus
    rw [typeof_wordValue hx] at ha
    rw [typeof_wordValue (Nat.mod_lt _ (Nat.two_pow_pos _))]
    unfold Op.sort at hs
    split at hs <;> simp at hs <;> obtain ⟨_, rfl⟩ := hs
    all_goals simp_all [Srt.toSmt]
  | wordBinary hx hy | concat hx hy =>
    obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hus
    rw [typeof_wordValue hx] at ha
    rw [typeof_wordValue hy] at hb
    rw [typeof_wordValue (Nat.mod_lt _ (Nat.two_pow_pos _))]
    unfold Op.sort at hs
    split at hs <;> simp at hs <;> obtain ⟨_, rfl⟩ := hs
    all_goals simp_all [Srt.toSmt]
  | intToWord =>
    have hlt : ∀ (x : Int) (w : Nat), (x % ((2 ^ w : Nat) : Int)).toNat < 2 ^ w := by
      intro x w
      have hpos : (0 : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos w
      have := Int.emod_lt_of_pos x hpos
      have := Int.emod_nonneg x hpos.ne'
      omega
    rw [typeof_wordValue (hlt _ _)]
    unfold Op.sort at hs
    split at hs <;> simp at hs <;> obtain ⟨_, rfl⟩ := hs
    all_goals simp_all [Srt.toSmt]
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
