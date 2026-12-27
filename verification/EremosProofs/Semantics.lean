import Cpc.Proofs.Canonical.TypeDefaultBasic
import Cpc.Proofs.ModelEval
import EremosProofs.Datatype
import EremosProofs.Maps
import EremosProofs.Problem
import EremosProofs.TextOp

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
  | distinct {us} {b : Bool} (hb : b = true ↔ us.Pairwise (· ≠ ·)) : Spec .distinct us (.Boolean b)
  | ite {c u v} (h : __smtx_typeof_value u = __smtx_typeof_value v) :
      Spec .ite [.Boolean c, u, v] (if c then u else v)
  | add {x y} : Spec .add [.Numeral x, .Numeral y] (.Numeral (x + y))
  | mul {x y} : Spec .mul [.Numeral x, .Numeral y] (.Numeral (x * y))
  | le {x y} : Spec .le [.Numeral x, .Numeral y] (.Boolean (decide (x ≤ y)))
  | div {x k} (hk : k ≠ 0) : Spec (.div k) [.Numeral x] (.Numeral (x / k))
  | mod {x k} (hk : k ≠ 0) : Spec (.mod k) [.Numeral x] (.Numeral (x % k))
  | quotient {x y z} (h : y ≠ 0 → z = x / y) : Spec .quotient [.Numeral x, .Numeral y] (.Numeral z)
  | remainder {x y z} (h : y ≠ 0 → z = x % y) :
      Spec .remainder [.Numeral x, .Numeral y] (.Numeral z)
  | real {q} : Spec (.real q) [] (.Real q)
  | realAdd {x y} : Spec .realAdd [.Real x, .Real y] (.Real (x + y))
  | realMul {x y} : Spec .realMul [.Real x, .Real y] (.Real (x * y))
  | realLe {x y : ℝ} {b : Bool} (h : b = true ↔ x ≤ y) : Spec .realLe [.Real x, .Real y] (.Boolean b)
  | realDiv {x y z} (h : y ≠ 0 → z = x / y) : Spec .realDiv [.Real x, .Real y] (.Real z)
  | toReal {x : Int} : Spec .toReal [.Numeral x] (.Real x)
  | floor {x : ℝ} : Spec .floor [.Real x] (.Numeral ⌊x⌋)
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
  | construct {d : Datatype} {c ss us} (h : d.fields c = some ss) (hus : Typed us ss) :
      Spec (.construct d c) us (d.built c us)
  | select {d : Datatype} {c k ss s u v} (h : d.fields c = some ss) (hs : ss[k]? = some s)
      (hu : __smtx_typeof_value u = Srt.toSmt (.datatype d)) (hv : __smtx_typeof_value v = s.toSmt)
      (hbuilt : ∀ us, u = d.built c us → us[k]? = some v) : Spec (.select d c k) [u] v
  | test {d : Datatype} {c u} {b : Bool} (hu : __smtx_typeof_value u = Srt.toSmt (.datatype d))
      (hb : b = true ↔ ∃ us, u = d.built c us) : Spec (.test d c) [u] (.Boolean b)
  | read {m i} : Spec .read [.Map m, i] (__smtx_map_lookup m i)
  | write {m n i e} (ht : __smtx_typeof_map_value n = __smtx_typeof_map_value m)
      (h : ∀ j, __smtx_map_lookup n j = if j = i then e else __smtx_map_lookup m j) :
      Spec .write [.Map m, i, e] (.Map n)
  | difference {m n i A B} (hm : __smtx_typeof_map_value m = .Map A B)
      (hi : __smtx_typeof_value i = A)
      (h : m ≠ n → __smtx_map_lookup m i ≠ __smtx_map_lookup n i) :
      Spec .difference [.Map m, .Map n] i
  | setDifference {m n i A} (hm : __smtx_typeof_value (.Set m) = .Set A)
      (hi : __smtx_typeof_value i = A)
      (h : m ≠ n → __smtx_map_lookup m i ≠ __smtx_map_lookup n i) :
      Spec .difference [.Set m, .Set n] i
  | emptySet {s m} (h : __smtx_typeof_value (.Set m) = Srt.toSmt (.set s))
      (hm : ∀ x, __smtx_map_lookup m x = .Boolean false) :
      Spec (.emptySet s) [] (.Set m)
  | singleton {u m} (h : __smtx_typeof_value (.Set m) = .Set (__smtx_typeof_value u))
      (hm : ∀ x, Has m x ↔ x = u) : Spec .singleton [u] (.Set m)
  | setOp {f : SetOp} {m n k} (h : __smtx_typeof_value (.Set k) = __smtx_typeof_value (.Set m))
      (hk : ∀ x (a b : Bool), (a = true ↔ Has m x) → (b = true ↔ Has n x) →
        (Has k x ↔ f.apply a b = true)) : Spec (.setOp f) [.Set m, .Set n] (.Set k)
  | member {m x} {b : Bool} (h : __smtx_map_lookup m x = .Boolean b) :
      Spec .member [.Set m, x] (.Boolean b)
  | isSingleton {s m} {b : Bool} (h : b = true ↔ ∃ x, ∀ y, Has m y ↔ y = x) :
      Spec (.isSingleton s) [.Set m] (.Boolean b)
  | text {f : TextOp} {vs v} (hvs : List.Forall₂ Val.IsPlain vs f.params) (h : f.Means vs v)
      (hv : v.IsPlain f.result) : Spec (.text f) (vs.map Val.plain) v.plain

/-- What `distinctTerm` says about the values of its arguments. -/
noncomputable def distinctValue : List SmtValue → SmtValue
  | [] => .Boolean true
  | u :: us => us.foldr (init := distinctValue us) fun v r =>
      __smtx_model_eval_and (__smtx_model_eval_not (__smtx_model_eval_eq u v)) r

theorem eval_distinct (M : SmtModel) : ∀ ts : List SmtTerm,
    __smtx_model_eval M (distinctTerm ts) = distinctValue (ts.map (__smtx_model_eval M))
  | [] => by simp only [distinctTerm, __smtx_model_eval, List.map_nil, distinctValue]
  | t :: ts => by
    have key : ∀ us : List SmtTerm, __smtx_model_eval M
        (us.foldr (fun b r => .and (.not (.eq t b)) r) (distinctTerm ts)) =
          (us.map (__smtx_model_eval M)).foldr (init := distinctValue (ts.map (__smtx_model_eval M)))
            fun v r => __smtx_model_eval_and
              (__smtx_model_eval_not (__smtx_model_eval_eq (__smtx_model_eval M t) v)) r := by
      intro us
      induction us with
      | nil => exact eval_distinct M ts
      | cons u us ih => simp only [List.foldr_cons, List.map_cons, __smtx_model_eval, ih]
    exact key ts

/-- If equality gives truth values, then so does `distinctValue`. -/
theorem distinctValue_eq : ∀ {us : List SmtValue},
    us.Pairwise (fun u v => ∃ b : Bool, __smtx_model_eval_eq u v = .Boolean b ∧ (b = true ↔ u = v)) →
      ∃ b : Bool, distinctValue us = .Boolean b ∧ (b = true ↔ us.Pairwise (· ≠ ·))
  | [], _ => ⟨true, rfl, by simp⟩
  | u :: us, h => by
    obtain ⟨hu, h⟩ := List.pairwise_cons.1 h
    obtain ⟨c, hc, hiff⟩ := distinctValue_eq h
    have key : ∀ vs : List SmtValue, (∀ v ∈ vs, ∃ b : Bool,
        __smtx_model_eval_eq u v = .Boolean b ∧ (b = true ↔ u = v)) →
        ∃ b : Bool, vs.foldr (init := distinctValue us) (fun v r =>
            __smtx_model_eval_and (__smtx_model_eval_not (__smtx_model_eval_eq u v)) r) = .Boolean b ∧
          (b = true ↔ (∀ v ∈ vs, u ≠ v) ∧ c = true) := by
      intro vs hvs
      induction vs with
      | nil => exact ⟨c, hc, by simp⟩
      | cons v vs ih =>
        simp only [List.mem_cons, forall_eq_or_imp] at hvs
        obtain ⟨x, hx, hxiff⟩ := hvs.1
        obtain ⟨y, hy, hyiff⟩ := ih hvs.2
        refine ⟨!x && y, ?_, ?_⟩
        · rw [List.foldr_cons, hy, hx]
          simp [__smtx_model_eval_not, __smtx_model_eval_and, native_not, SmtEval.native_and]
        · simp only [Bool.and_eq_true, hyiff, List.mem_cons, forall_eq_or_imp, ne_eq, ← hxiff,
            Bool.not_eq_true', Bool.not_eq_true, and_assoc]
    obtain ⟨b, hb, hbiff⟩ := key us hu
    exact ⟨b, hb, by rw [hbiff, hiff, List.pairwise_cons]⟩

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

/-- Applying a function to a value of its parameter's type gives one of its result's. -/
theorem apply_ranges {M : SmtModel} (hM : model_wf M) {A B : SmtType}
    (hT : __smtx_type_wf (.FunType A B) = true) {f x : SmtValue}
    (hf : __smtx_typeof_value f = .FunType A B) (hx : __smtx_typeof_value x = A) :
    Ranges M B (__smtx_model_eval_apply M f x) := by
  obtain ⟨e, rfl⟩ := eq_fun_of_typeof hf
  have hvalue : x ≠ .NotValue := by
    rintro rfl
    simp only [__smtx_typeof_value] at hx
    subst hx
    simp [__smtx_type_wf, __smtx_type_wf_component, SmtEval.native_and, __smtx_inhabited_type] at hT
  have := hM.2.2.1 e _ _ _ hT hx
  unfold __smtx_model_eval_apply
  split
  · next h => exact absurd rfl hvalue
  · next h _ => simp at h
  · next h _ => simp at h
  · next h _ =>
    simp only [SmtValue.Fun.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact this
  · simp_all

/-- What a model gives for the division of a number by `0` is a number. -/
theorem byZero_numeral {M : SmtModel} (hM : model_wf M) (f : native_String) (x : Int) :
    ∃ z, __smtx_model_eval_apply M (native_model_lookup M f (.FunType .Int .Int)) (.Numeral x) =
      .Numeral z := by
  have hT : __smtx_type_wf (.FunType .Int .Int) = true := functionType_wf [.int] .int
  exact eq_numeral_of_typeof
    (apply_ranges hM hT (hM.1 false f _ hT) (by simp [__smtx_typeof_value])).1

/-- What a model gives for the division of a real number by `0` is a real number. -/
theorem byZero_real {M : SmtModel} (hM : model_wf M) (f : native_String) (x : ℝ) :
    ∃ z, __smtx_model_eval_apply M (native_model_lookup M f (.FunType .Real .Real)) (.Real x) =
      .Real z := by
  have hT : __smtx_type_wf (.FunType .Real .Real) = true := functionType_wf [.real] .real
  exact eq_real_of_typeof
    (apply_ranges hM hT (hM.1 false f _ hT) (by simp [__smtx_typeof_value])).1

/-- A function applied to arguments of the right sorts has a value of its result's sort. -/
theorem application_ranges {M : SmtModel} (hM : model_wf M) {s : Srt} : ∀ {ps : List Srt}
    {f : SmtTerm} {ts : List SmtTerm}, (∀ s d i j, f ≠ .DtSel s d i j) →
    (∀ s d i, f ≠ .DtTester s d i) → Ranges M (functionType ps s) (__smtx_model_eval M f) →
    List.Forall₂ (fun t s => __smtx_typeof_value (__smtx_model_eval M t) = Srt.toSmt s) ts ps →
    Ranges M s.toSmt (__smtx_model_eval M (ts.foldl .Apply f))
  | [], _, _, _, _, hf, .nil => hf
  | p :: ps, f, t :: ts, hsel, htest, hf, .cons ht hts => by
    refine application_ranges hM (ps := ps) (f := .Apply f t) (by simp) (by simp) ?_ hts
    rw [eval_apply hsel htest]
    exact apply_ranges hM (functionType_wf (p :: ps) s) hf.1 ht

/-! ### Datatypes -/

theorem ne_notValue {v : SmtValue} {s : Srt} (h : __smtx_typeof_value v = s.toSmt) :
    v ≠ .NotValue := by
  rintro rfl
  exact s.toSmt_ne_none (by rw [← h]; simp [__smtx_typeof_value])

namespace Datatype

variable (d : Datatype) {M : SmtModel} {c k : Nat} {ss : List Srt} {s : Srt}

theorem eval_apply_built (us : List SmtValue) {x : SmtValue} (hx : x ≠ .NotValue) :
    __smtx_model_eval_apply M (d.built c us) x = d.built c (us ++ [x]) := by
  rcases List.eq_nil_or_concat us with rfl | ⟨us, u, rfl⟩ <;>
    cases x <;> simp_all [built, __smtx_model_eval_apply]

/-- A constructor applied to terms builds its value from theirs. -/
theorem eval_construct : ∀ {ts : List SmtTerm} {f : SmtTerm} {us : List SmtValue},
    (∀ s d i j, f ≠ .DtSel s d i j) → (∀ s d i, f ≠ .DtTester s d i) →
    __smtx_model_eval M f = d.built c us → (∀ t ∈ ts, __smtx_model_eval M t ≠ .NotValue) →
    __smtx_model_eval M (ts.foldl .Apply f) = d.built c (us ++ ts.map (__smtx_model_eval M))
  | [], _, _, _, _, hf, _ => by simpa using hf
  | t :: ts, f, us, hsel, htest, hf, hts => by
    have := eval_construct (ts := ts) (f := .Apply f t) (us := us ++ [__smtx_model_eval M t])
      (by simp) (by simp)
      (by rw [eval_apply hsel htest, hf, d.eval_apply_built us (hts t (by simp))])
      fun t ht => hts t (by simp [ht])
    simpa using this

/-- The value of a selector. -/
theorem eval_sel (hM : model_wf M) (h : d.fields c = some ss) (hs : ss[k]? = some s)
    {u v : SmtValue} (hu : __smtx_typeof_value u = Srt.toSmt (.datatype d))
    (hv : v = __smtx_model_eval_dt_sel M (native_string_lit d.name) d.block.toSmt c k u) :
    __smtx_typeof_value v = s.toSmt ∧ (∀ us, u = d.built c us → us[k]? = some v) ∧
      (__smtx_value_canonical M.usortDom u = true → __smtx_value_canonical M.usortDom v = true) := by
  subst hv
  obtain ⟨c', us, ss', h', hus, rfl⟩ := d.exists_built hu
  simp only [__smtx_model_eval_dt_sel, head_built, native_ite, native_veq, SmtValue.DtCons.injEq,
    true_and, decide_eq_true_eq]
  split
  · next hc =>
    subst hc
    obtain rfl : ss' = ss := by simpa [h'] using h
    have hlen := hus.length_eq
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hs
    rw [d.num_sels h, ← hlen, built, nth_foldl_apply _ _ (hlen ▸ hk)]
    refine ⟨hus.get (hlen ▸ hk) hk, fun vs hvs => ?_, fun hc => ?_⟩
    · obtain ⟨_, rfl⟩ := d.built_inj hvs
      simp [hlen, hk]
    · exact (d.canonical_built _).1 hc _ (List.getElem_mem _)
  · next hc =>
    have hT : __smtx_type_wf (.FunType (Srt.datatype d).toSmt s.toSmt) = true :=
      functionType_wf [.datatype d] s
    have hsel : __smtx_ret_typeof_sel (native_string_lit d.name) d.block.toSmt c k = s.toSmt := by
      rw [d.typeof_selector h, hs]; rfl
    rw [hsel]
    have := apply_ranges hM hT (hM.1 false (native_wrong_apply_sel_id c k) _ hT) hu
    exact ⟨this.1, fun vs hvs => absurd (d.built_inj hvs).1 hc, fun _ => this.2⟩

/-- The value of a tester. -/
theorem eval_tester {u : SmtValue} (hu : __smtx_typeof_value u = Srt.toSmt (.datatype d)) :
    ∃ b : Bool, __smtx_model_eval_dt_tester (native_string_lit d.name) d.block.toSmt c u = .Boolean b ∧
      (b = true ↔ ∃ us, u = d.built c us) := by
  obtain ⟨c', us, ss', h', hus, rfl⟩ := d.exists_built hu
  refine ⟨_, rfl, ?_⟩
  simp only [head_built, native_veq, SmtValue.DtCons.injEq, true_and, decide_eq_true_eq]
  exact ⟨fun h => ⟨us, by rw [h]⟩, fun ⟨vs, h⟩ => (d.built_inj h).1⟩

end Datatype

/-! ### Arrays -/

/-- The index that Logos picks for two arrays. -/
theorem difference_ranges {M : SmtModel} (hM : model_wf M) {A B : SmtType}
    (hA : __smtx_type_wf_component A = true) {m n : SmtMap}
    (hm : __smtx_typeof_map_value m = .Map A B) (hn : __smtx_typeof_map_value n = .Map A B)
    (hcm : __smtx_map_canonical M.usortDom m = true)
    (hcn : __smtx_map_canonical M.usortDom n = true) :
    Ranges M A (__smtx_map_diff M (.Map m) (.Map n)) ∧
      (m ≠ n → __smtx_map_lookup m (__smtx_map_diff M (.Map m) (.Map n)) ≠
        __smtx_map_lookup n (__smtx_map_diff M (.Map m) (.Map n))) := by
  simp only [__smtx_map_diff, hm, hn, native_ite, native_Teq, SmtEval.native_and, decide_true,
    Bool.and_self, ite_true]
  split
  · next h =>
    refine ⟨⟨h.choose_spec.1, h.choose_spec.2.1⟩, fun _ => ?_⟩
    simpa [native_veq] using h.choose_spec.2.2
  · next h =>
    refine ⟨?_, fun hne => absurd (map_ext hM.2.2.2 hA hcm hcn hm hn fun i hi hc => ?_) hne⟩
    · simp only [__smtx_type_wf_component, SmtEval.native_and, Bool.and_eq_true] at hA
      exact type_default_kernel hM.2.2.2 A hA.1 hA.2
    · by_contra hne
      exact h ⟨i, hi, hc, by simpa [native_veq] using hne⟩

/-- The value that Logos picks for two sets. -/
theorem difference_ranges_set {M : SmtModel} (hM : model_wf M) {A : SmtType}
    (hA : __smtx_type_wf_component A = true) {m n : SmtMap} (hm : IsSet M.usortDom A m)
    (hn : IsSet M.usortDom A n) :
    Ranges M A (__smtx_map_diff M (.Set m) (.Set n)) ∧
      (m ≠ n → __smtx_map_lookup m (__smtx_map_diff M (.Set m) (.Set n)) ≠
        __smtx_map_lookup n (__smtx_map_diff M (.Set m) (.Set n))) :=
  difference_ranges hM hA hm.1 hn.1 hm.2.1 hn.2.1

/-- The value of an operator on two sets. -/
theorem SetOp.eval_toSmt {M : SmtModel} (f : SetOp) {A : SmtType} {m n : SmtMap} {a b : SmtTerm}
    (ha : __smtx_model_eval M a = .Set m) (hb : __smtx_model_eval M b = .Set n)
    (hm : IsSet M.usortDom A m) (hn : IsSet M.usortDom A n) :
    ∃ k, __smtx_model_eval M (f.toSmt a b) = .Set k ∧ IsSet M.usortDom A k ∧
      ∀ x (a b : Bool), (a = true ↔ Has m x) → (b = true ↔ Has n x) →
        (Has k x ↔ f.apply a b = true) := by
  have hno : ∀ x, ¬Has (.default A (.Boolean false)) x := by simp [Has, __smtx_map_lookup]
  have hindex := index_typeof hm.1
  cases f with
  | union =>
    obtain ⟨h, hk⟩ := those_spec false (n := .default A (.Boolean false)) hm hn
    refine ⟨_, by simp only [toSmt, __smtx_model_eval, ha, hb, __smtx_model_eval_set_union,
      __smtx_set_union, hindex], h, fun x a b ha hb => ?_⟩
    rw [hk]; simp [apply, ha, hb, hno, or_comm]
  | inter =>
    obtain ⟨h, hk⟩ := those_spec true (n := n) hm (isSet_empty A)
    refine ⟨_, by simp only [toSmt, __smtx_model_eval, ha, hb, __smtx_model_eval_set_inter,
      __smtx_set_inter, hindex], h, fun x a b ha hb => ?_⟩
    rw [hk]; simp [apply, ha, hb, hno]
  | minus =>
    obtain ⟨h, hk⟩ := those_spec false (n := n) hm (isSet_empty A)
    refine ⟨_, by simp only [toSmt, __smtx_model_eval, ha, hb, __smtx_model_eval_set_minus,
      __smtx_set_minus, hindex], h, fun x a b ha hb => ?_⟩
    rw [hk]; simp [apply, ha, ← hb, hno]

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

/-- The value of an application meets the specification of its operator, if a variable of the
right sort ranges over the value of each argument. -/
theorem Op.spec_toSmt {M : SmtModel} (hM : model_wf M) {op : Op} {ss : List Srt} {s : Srt}
    (hs : op.sort ss = some s) {ts : List SmtTerm}
    (hranges : List.Forall₂ (fun t s => Ranges M (Srt.toSmt s) (__smtx_model_eval M t)) ts ss) :
    op.Spec (ts.map (__smtx_model_eval M)) (__smtx_model_eval M (op.toSmt ts)) := by
  have hts := hranges.imp fun _ _ h => h.1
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
  · next s ss =>
    split at hs
    · next hall =>
      have htyped : ∀ u ∈ ts.map (__smtx_model_eval M), __smtx_typeof_value u = s.toSmt := by
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        intro t ht
        obtain ⟨s', hs', h⟩ := Problem.exists_of_mem hts t ht
        rcases List.mem_cons.1 hs' with rfl | hs'
        · exact h
        · exact hall _ hs' ▸ h
      obtain ⟨b, hb, hiff⟩ := distinctValue_eq (us := ts.map (__smtx_model_eval M))
        (List.pairwise_of_forall_mem_list fun u hu v _ => by
          unfold __smtx_model_eval_eq
          split
          · have := htyped _ hu
            rw [__smtx_typeof_value] at this
            exact absurd this.symm (Srt.toSmt_ne_regLan _)
          · exact ⟨_, rfl, by simp [native_veq]⟩)
      rw [Op.toSmt, eval_distinct, hb]
      exact .distinct hiff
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
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    obtain ⟨x, hx⟩ := eq_numeral_of_typeof ha
    obtain ⟨y, hy⟩ := eq_numeral_of_typeof hb
    obtain ⟨z, hz⟩ := byZero_numeral hM native_div_by_zero_id x
    simp only [Op.toSmt, List.map_cons, List.map_nil, __smtx_model_eval, hx, hy, hz,
      __smtx_model_eval_eq, native_veq, SmtValue.Numeral.injEq]
    by_cases h : y = 0 <;> simp only [h, decide_true, decide_false, __smtx_model_eval_ite,
      __smtx_model_eval_div_total, native_div_total] <;> exact .quotient (by simp [h])
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    obtain ⟨x, hx⟩ := eq_numeral_of_typeof ha
    obtain ⟨y, hy⟩ := eq_numeral_of_typeof hb
    obtain ⟨z, hz⟩ := byZero_numeral hM native_mod_by_zero_id x
    simp only [Op.toSmt, List.map_cons, List.map_nil, __smtx_model_eval, hx, hy, hz,
      __smtx_model_eval_eq, native_veq, SmtValue.Numeral.injEq]
    by_cases h : y = 0 <;> simp only [h, decide_true, decide_false, __smtx_model_eval_ite,
      __smtx_model_eval_mod_total, native_mod_total] <;> exact .remainder (by simp [h])
  -- Real numbers.
  · cases hts; simpa [Op.toSmt, __smtx_model_eval, native_rat_to_real] using Spec.real
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    obtain ⟨x, hx⟩ := eq_real_of_typeof ha
    obtain ⟨y, hy⟩ := eq_real_of_typeof hb
    simpa [Op.toSmt, __smtx_model_eval, hx, hy, __smtx_model_eval_plus, native_rplus]
      using Spec.realAdd
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    obtain ⟨x, hx⟩ := eq_real_of_typeof ha
    obtain ⟨y, hy⟩ := eq_real_of_typeof hb
    simpa [Op.toSmt, __smtx_model_eval, hx, hy, __smtx_model_eval_mult, native_rmult]
      using Spec.realMul
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    obtain ⟨x, hx⟩ := eq_real_of_typeof ha
    obtain ⟨y, hy⟩ := eq_real_of_typeof hb
    simp only [Op.toSmt, List.map_cons, List.map_nil, __smtx_model_eval, hx, hy,
      __smtx_model_eval_leq, native_rleq]
    exact .realLe (by simp)
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hts
    obtain ⟨x, hx⟩ := eq_real_of_typeof ha
    obtain ⟨y, hy⟩ := eq_real_of_typeof hb
    obtain ⟨z, hz⟩ := byZero_real hM native_qdiv_by_zero_id x
    simp only [Op.toSmt, List.map_cons, List.map_nil, __smtx_model_eval, hx, hy, hz,
      __smtx_to_real_coerce, __smtx_model_eval_eq, native_veq, native_mk_real, Int.cast_zero,
      zero_div, SmtValue.Real.injEq]
    by_cases h : y = 0 <;> simp only [h, decide_true, decide_false, __smtx_model_eval_ite,
      __smtx_model_eval_qdiv_total, native_rdiv_total] <;> exact .realDiv (by simp [h])
  · obtain _ | ⟨ha, _ | _⟩ := hts
    obtain ⟨x, hx⟩ := eq_numeral_of_typeof ha
    simpa [Op.toSmt, __smtx_model_eval, hx, __smtx_model_eval_to_real, native_int_to_real]
      using Spec.toReal
  · obtain _ | ⟨ha, _ | _⟩ := hts
    obtain ⟨x, hx⟩ := eq_real_of_typeof ha
    simpa [Op.toSmt, __smtx_model_eval, hx, __smtx_model_eval_to_int, native_real_to_int]
      using Spec.floor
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
  -- Datatypes.
  · next d c =>
    split at hs
    · next h =>
      have := d.eval_construct (M := M) (c := c) (ts := ts)
        (f := .DtCons (native_string_lit d.name) d.block.toSmt c) (us := []) (by simp) (by simp)
        (by simp only [__smtx_model_eval]; rfl) (by
          intro t ht
          obtain ⟨s, _, h⟩ := Problem.exists_of_mem hts t ht
          exact ne_notValue h)
      rw [Op.toSmt, this, List.nil_append]
      exact .construct h (List.forall₂_map_left_iff.2 hts)
    · simp at hs
  · next d c k e =>
    obtain _ | ⟨ha, _ | _⟩ := hts
    split at hs
    · next he =>
      subst he
      obtain ⟨ss, h, hs⟩ := Option.bind_eq_some_iff.1 hs
      simp only [Op.toSmt, List.map_cons, List.map_nil, __smtx_model_eval]
      have := e.eval_sel hM h hs ha rfl
      exact .select h hs ha this.1 this.2.1
    · simp at hs
  · next d c e =>
    obtain _ | ⟨ha, _ | _⟩ := hts
    split at hs
    · next he =>
      obtain ⟨rfl, _⟩ := he
      obtain ⟨b, hb, h⟩ := e.eval_tester (c := c) ha
      simp only [Op.toSmt, List.map_cons, List.map_nil, __smtx_model_eval]
      rw [hb]
      exact .test ha h
    · simp at hs
  -- Arrays.
  · obtain _ | ⟨ha, _ | ⟨_, _ | _⟩⟩ := hts
    obtain ⟨m, hm, _⟩ := eq_map_of_typeof ha
    simpa only [Op.toSmt, List.map, __smtx_model_eval, hm, __smtx_model_eval_select,
      __smtx_map_select] using Spec.read
  · obtain _ | ⟨ha, _ | ⟨hi, _ | ⟨he, _ | _⟩⟩⟩ := hranges
    split at hs
    · next h =>
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨m, hm, ht⟩ := eq_map_of_typeof ha.1
      have hc := ha.2
      simp only [hm, __smtx_value_canonical] at hc
      simp only [Op.toSmt, List.map, __smtx_model_eval, hm, __smtx_model_eval_store, __smtx_map_store]
      exact .write ((typeof_update hi.1 he.1 ht).trans ht.symm) fun j => lookup_update j hc
    · simp at hs
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hranges
    split at hs
    · next h =>
      subst h
      obtain ⟨m, hm, htm⟩ := eq_map_of_typeof ha.1
      obtain ⟨n, hn, htn⟩ := eq_map_of_typeof hb.1
      have hcm := ha.2
      have hcn := hb.2
      simp only [hm, hn, __smtx_value_canonical] at hcm hcn
      simp only [Op.toSmt, List.map, __smtx_model_eval, hm, hn]
      have := difference_ranges hM (Srt.type_wf_component _) htm htn hcm hcn
      exact .difference htm this.1.1 this.2
    · simp at hs
  -- Sets.
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hranges
    split at hs
    · next h =>
      subst h
      obtain ⟨m, hm, _⟩ := eq_set_of_typeof ha.1
      obtain ⟨n, hn, _⟩ := eq_set_of_typeof hb.1
      have := difference_ranges_set hM (Srt.type_wf_component _) (isSet_iff.2 (hm ▸ ha))
        (isSet_iff.2 (hn ▸ hb))
      simp only [Op.toSmt, List.map, __smtx_model_eval, hm, hn]
      exact .setDifference (hm ▸ ha.1) this.1.1 this.2
    · simp at hs
  · cases hts
    simp only [Op.toSmt, List.map, __smtx_model_eval]
    exact .emptySet (isSet_iff.1 (isSet_empty (uc := M.usortDom) _)).1
      (by simp [__smtx_map_lookup])
  · obtain _ | ⟨ha, _ | _⟩ := hranges
    simp only [Op.toSmt, List.map, __smtx_model_eval, __smtx_model_eval_set_singleton]
    exact .singleton (by simp [__smtx_typeof_value, __smtx_typeof_map_value, native_ite,
      native_Teq, __smtx_map_to_set_type]) has_singleton
  · obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hranges
    split at hs
    · next h =>
      subst h
      obtain ⟨m, hm, _⟩ := eq_set_of_typeof ha.1
      obtain ⟨n, hn, _⟩ := eq_set_of_typeof hb.1
      obtain ⟨k, hk, hset, hspec⟩ := SetOp.eval_toSmt ‹SetOp› hm hn (isSet_iff.2 (hm ▸ ha))
        (isSet_iff.2 (hn ▸ hb))
      simp only [Op.toSmt, List.map, hm, hn, hk]
      exact .setOp ((isSet_iff.1 hset).1.trans (hm ▸ ha.1).symm) hspec
    · simp at hs
  · obtain _ | ⟨ha, _ | ⟨_, _ | _⟩⟩ := hranges
    obtain ⟨m, hm, _⟩ := eq_set_of_typeof ha.1
    simp only [Op.toSmt, List.map, __smtx_model_eval, hm, __smtx_model_eval_set_member,
      __smtx_map_select]
    obtain ⟨b, hb, _⟩ := (isSet_iff.2 (hm ▸ ha)).lookup (__smtx_model_eval M _)
    rw [hb]
    exact .member hb
  · next s t =>
    obtain _ | ⟨ha, _ | _⟩ := hranges
    split at hs
    · next h =>
      subst h
      obtain ⟨m, hm, _⟩ := eq_set_of_typeof ha.1
      have hset := isSet_iff.2 (hm ▸ ha)
      obtain ⟨⟨hd, hcd⟩, hdiff⟩ := difference_ranges_set hM (Srt.type_wf_component _) hset
        (isSet_empty _)
      simp only [Op.toSmt, List.map, __smtx_model_eval, hm, __smtx_model_eval_set_singleton,
        __smtx_model_eval_eq, hd]
      refine .isSingleton ?_
      simp only [native_veq, decide_eq_true_eq, SmtValue.Set.injEq]
      refine ⟨fun h => ⟨_, fun y => by rw [h]; exact has_singleton y⟩, fun ⟨x, hx⟩ => ?_⟩
      have hin := hdiff (by rintro rfl; simpa [Has, __smtx_map_lookup] using (hx x).2 rfl)
      refine hset.ext (isSet_singleton hd hcd) fun y => ?_
      obtain ⟨b, hb, hb'⟩ := hset.lookup (__smtx_map_diff M (.Set m) (.Set (.default t.toSmt (.Boolean false))))
      rw [hb] at hin
      have : b = true := by simpa [__smtx_map_lookup] using hin
      rw [has_singleton, hx, (hx _).1 (hb'.1 this)]
    · simp at hs
  -- Strings.
  · split at hs
    · next f h =>
      obtain ⟨rfl, hf⟩ := h
      obtain ⟨vs, hvs, hplain⟩ := Val.exists_plain (List.forall₂_map_left_iff.2 hts)
      obtain ⟨v, hv, heval, hresult⟩ := f.eval_toSmt M hf hvs hplain
      rw [hvs, Op.toSmt, heval]
      exact .text hplain hv hresult
    · simp at hs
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
    split at hs <;> simp at hs <;> obtain ⟨_, hs⟩ := hs <;> try subst hs
    all_goals simp_all [Srt.toSmt]
  | wordUnary hx | extract _ _ hx | signExtend hx | zeroExtend hx =>
    obtain _ | ⟨ha, _ | _⟩ := hus
    rw [typeof_wordValue hx] at ha
    rw [typeof_wordValue (Nat.mod_lt _ (Nat.two_pow_pos _))]
    unfold Op.sort at hs
    split at hs <;> simp at hs <;> obtain ⟨_, hs⟩ := hs <;> try subst hs
    all_goals simp_all [Srt.toSmt]
  | wordBinary hx hy | concat hx hy =>
    obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hus
    rw [typeof_wordValue hx] at ha
    rw [typeof_wordValue hy] at hb
    rw [typeof_wordValue (Nat.mod_lt _ (Nat.two_pow_pos _))]
    unfold Op.sort at hs
    split at hs <;> simp at hs <;> obtain ⟨_, hs⟩ := hs <;> try subst hs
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
    split at hs <;> simp at hs <;> obtain ⟨_, hs⟩ := hs <;> try subst hs
    all_goals simp_all [Srt.toSmt]
  | @construct d c _ _ h hus' =>
    simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq] at hs
    rw [← hs.2, d.typeof_built h hus']
  | @select d c k ss' s' _ _ h hs' hu hv =>
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hus.length_eq.symm
    cases b <;> simp only [Op.sort, reduceCtorEq, Option.ite_none_right_eq_some, h, Option.bind_some,
      hs', Option.some.injEq] at hs
    rw [← hs.2, hv]
  | read =>
    obtain ⟨t, rfl⟩ := Op.sort_read hs
    obtain _ | ⟨ha, _⟩ := hus
    exact typeof_lookup _ ha
  | write ht =>
    obtain ⟨t, u, rfl, rfl⟩ := Op.sort_write hs
    obtain _ | ⟨ha, _⟩ := hus
    exact ht.trans ha
  | difference hm hi =>
    rcases Op.sort_difference hs with ⟨t, rfl⟩ | rfl <;> obtain _ | ⟨ha, _⟩ := hus
    · exact hi.trans (SmtType.Map.inj (hm.symm.trans ha)).1
    · simp [__smtx_typeof_value, hm, Srt.toSmt] at ha
  | setDifference hm hi =>
    rcases Op.sort_difference hs with ⟨t, rfl⟩ | rfl <;> obtain _ | ⟨ha, _⟩ := hus
    · rw [hm] at ha; simp [Srt.toSmt] at ha
    · exact hi.trans (SmtType.Set.inj (hm.symm.trans ha))
  | emptySet h =>
    cases hus
    simp only [Op.sort, Option.some.injEq] at hs
    rw [← hs, h]
  | singleton h =>
    obtain _ | ⟨ha, _ | _⟩ := hus
    simp only [Op.sort, Option.some.injEq] at hs
    rw [← hs, h, ha, Srt.toSmt]
  | setOp h =>
    obtain ⟨t, rfl, rfl⟩ := Op.sort_setOp hs
    obtain _ | ⟨ha, _⟩ := hus
    exact h.trans ha
  | text _ _ hv =>
    simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq] at hs
    rw [← hs.2, hv.typeof]
  | _ =>
    unfold Op.sort at hs
    split at hs <;> simp at hs <;> obtain ⟨_, hs⟩ := hs <;> try subst hs
    all_goals simp_all [__smtx_typeof_value, Srt.toSmt]

/-! ### Canonical values -/

/-- The sorts whose values are all canonical because of their type. -/
def Srt.isBasic : Srt → Bool
  | .bool | .int | .real | .string | .word _ => true
  | .declared _ | .datatype _ | .array _ _ | .set _ => false

/-- An operator gives a canonical value if its arguments have such values. -/
theorem Op.canonical {M : SmtModel} (hM : model_wf M) {op : Op} {ss : List Srt} {s : Srt}
    (hop : op.sort ss = some s) (hs : s.isBasic = false) {ts : List SmtTerm}
    (hranges : List.Forall₂ (fun t s => Ranges M (Srt.toSmt s) (__smtx_model_eval M t)) ts ss) :
    __smtx_value_canonical M.usortDom (__smtx_model_eval M (op.toSmt ts)) = true := by
  have htyped := hranges.imp fun _ _ h => h.1
  have hall : ∀ t ∈ ts, __smtx_value_canonical M.usortDom (__smtx_model_eval M t) = true := by
    intro t ht
    obtain ⟨_, _, h⟩ := Problem.exists_of_mem hranges t ht
    exact h.2
  unfold Op.sort at hop
  split at hop
  all_goals try (split at hop)
  all_goals try simp only [Option.some.injEq, reduceCtorEq] at hop
  all_goals try (subst hop; simp [Srt.isBasic] at hs; done)
  · rw [List.forall₂_nil_right_iff.1 hranges]
    simp only [Op.toSmt, __smtx_model_eval]
    exact hM.2.1 false _ _ (Srt.type_wf _)
  · next h =>
    obtain ⟨_, rfl⟩ := h
    rw [hop]
    refine (application_ranges (s := s) hM (by simp) (by simp) ⟨?_, ?_⟩ htyped).2 <;>
      simp only [__smtx_model_eval]
    · exact hM.1 false _ _ (functionType_wf _ _)
    · exact hM.2.1 false _ _ (functionType_wf _ _)
  · rw [List.forall₂_nil_right_iff.1 hranges]
    simp only [Op.toSmt, __smtx_model_eval]
    exact hM.2.1 true _ _ (Srt.type_wf _)
  · obtain _ | ⟨_, _ | _⟩ := hranges
    simp only [Op.toSmt, eval_choice]
    exact (pick_ranges hM _ _).2
  · next h =>
    subst h
    obtain _ | ⟨hc, _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩⟩ := hranges
    obtain ⟨c, hc⟩ := eq_boolean_of_typeof hc.1
    simp only [Op.toSmt, __smtx_model_eval, hc]
    cases c
    · simpa [__smtx_model_eval_ite] using hb.2
    · simpa [__smtx_model_eval_ite] using ha.2
  · next d c h =>
    have := d.eval_construct (M := M) (c := c) (ts := ts)
      (f := .DtCons (native_string_lit d.name) d.block.toSmt c) (us := []) (by simp) (by simp)
      (by simp only [__smtx_model_eval]; rfl) (by
        intro t ht
        obtain ⟨s, _, h⟩ := Problem.exists_of_mem htyped t ht
        exact ne_notValue h)
    rw [Op.toSmt, this, d.canonical_built]
    simpa using hall
  · next d c k e he =>
    subst he
    obtain _ | ⟨ha, _ | _⟩ := hranges
    obtain ⟨ss, h, hs⟩ := Option.bind_eq_some_iff.1 hop
    simp only [Op.toSmt, __smtx_model_eval]
    exact (e.eval_sel hM h hs ha.1 rfl).2.2 ha.2
  · obtain _ | ⟨ha, _ | ⟨_, _ | _⟩⟩ := hranges
    obtain ⟨m, hm, _⟩ := eq_map_of_typeof ha.1
    have hc := ha.2
    simp only [hm, __smtx_value_canonical] at hc
    simp only [Op.toSmt, __smtx_model_eval, hm, __smtx_model_eval_select, __smtx_map_select]
    exact canonical_lookup _ hc
  · obtain _ | ⟨ha, _ | ⟨hi, _ | ⟨he, _ | _⟩⟩⟩ := hranges
    obtain ⟨m, hm, _⟩ := eq_map_of_typeof ha.1
    have hc := ha.2
    simp only [hm, __smtx_value_canonical] at hc
    simp only [Op.toSmt, __smtx_model_eval, hm, __smtx_model_eval_store, __smtx_map_store,
      __smtx_value_canonical]
    exact canonical_update hi.2 he.2 hc
  · next h =>
    subst h
    obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hranges
    obtain ⟨m, hm, htm⟩ := eq_map_of_typeof ha.1
    obtain ⟨n, hn, htn⟩ := eq_map_of_typeof hb.1
    have hcm := ha.2
    have hcn := hb.2
    simp only [hm, hn, __smtx_value_canonical] at hcm hcn
    simp only [Op.toSmt, __smtx_model_eval, hm, hn]
    exact (difference_ranges hM (Srt.type_wf_component _) htm htn hcm hcn).1.2
  · next h =>
    subst h
    obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hranges
    obtain ⟨m, hm, _⟩ := eq_set_of_typeof ha.1
    obtain ⟨n, hn, _⟩ := eq_set_of_typeof hb.1
    simp only [Op.toSmt, __smtx_model_eval, hm, hn]
    exact (difference_ranges_set hM (Srt.type_wf_component _) (isSet_iff.2 (hm ▸ ha))
      (isSet_iff.2 (hn ▸ hb))).1.2
  · rw [List.forall₂_nil_right_iff.1 hranges]
    simp only [Op.toSmt, __smtx_model_eval]
    exact (isSet_iff.1 (isSet_empty _)).2
  · obtain _ | ⟨ha, _ | _⟩ := hranges
    simp only [Op.toSmt, __smtx_model_eval, __smtx_model_eval_set_singleton]
    exact (isSet_iff.1 (isSet_singleton rfl ha.2)).2
  · next h =>
    subst h
    obtain _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ := hranges
    obtain ⟨m, hm, _⟩ := eq_set_of_typeof ha.1
    obtain ⟨n, hn, _⟩ := eq_set_of_typeof hb.1
    obtain ⟨k, hk, hset, _⟩ := SetOp.eval_toSmt ‹SetOp› hm hn (isSet_iff.2 (hm ▸ ha))
      (isSet_iff.2 (hn ▸ hb))
    rw [Op.toSmt, hk]
    exact (isSet_iff.1 hset).2
  · next f _ =>
    subst hop
    cases f <;> simp [TextOp.result, Srt.isBasic] at hs

/-- A value of a basic sort is one that a variable of the sort ranges over. -/
theorem ranges_of_isBasic {M : SmtModel} {s : Srt} (hs : s.isBasic = true) {v : SmtValue}
    (ht : __smtx_typeof_value v = s.toSmt) : Ranges M s.toSmt v := by
  refine ⟨ht, ?_⟩
  cases s with
  | bool => obtain ⟨b, hb⟩ := eq_boolean_of_typeof ht; simp [hb, __smtx_value_canonical]
  | int => obtain ⟨n, hn⟩ := eq_numeral_of_typeof ht; simp [hn, __smtx_value_canonical]
  | real => obtain ⟨x, hx⟩ := eq_real_of_typeof ht; simp [hx, __smtx_value_canonical]
  | string =>
    obtain ⟨t, h, rfl⟩ := eq_text_of_typeof ht
    exact canonical_text _ h
  | word w =>
    obtain ⟨n, hlt, hn⟩ := eq_wordValue_of_typeof ht
    rw [hn]
    simp only [__smtx_value_canonical, native_ite, native_zleq, native_zeq,
      native_mod_total, pow2_natCast, ← Int.natCast_mod, Nat.mod_eq_of_lt hlt]
    simp
  | declared _ | datatype _ | array _ _ | set _ => simp [Srt.isBasic] at hs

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
private theorem spec_and_ranges (i : Nat) (s : Srt) (h : p.sortOf i = some s) :
    ∃ hi : i < p.nodes.size, p.nodes[i].op.Spec (p.nodes[i].args.map (p.den M)) (p.den M i) ∧
      Ranges M s.toSmt (p.den M i) := by
  induction i using Nat.strongRecOn generalizing s with
  | ind i ih =>
    obtain ⟨hi, ss, hs, hargs⟩ := sortOf_node h
    have hlt : ∀ a ∈ p.nodes[i].args, a < i := by
      intro a ha
      obtain ⟨_, _, h⟩ := exists_of_mem hargs a ha
      exact h.1
    have hranges : List.Forall₂ (fun a s => Ranges M (Srt.toSmt s) (p.den M a)) p.nodes[i].args ss :=
      hargs.imp fun a t h => (ih a h.1 t h.2).2.2
    have hterms : List.Forall₂ (fun t s => Ranges M (Srt.toSmt s) (__smtx_model_eval M t))
        (p.nodes[i].args.map p.term) ss := List.forall₂_map_left_iff.2 hranges
    have hspec := Op.spec_toSmt hM hs hterms
    rw [List.map_map] at hspec
    have htyped := hspec.typeof hs (List.forall₂_map_left_iff.2 (hranges.imp fun _ _ h => h.1))
    refine ⟨hi, ?_⟩
    simp only [den, term_node hi hlt]
    refine ⟨hspec, ?_⟩
    cases hb : s.isBasic with
    | true => exact ranges_of_isBasic hb htyped
    | false => exact ⟨htyped, Op.canonical hM hs hb hterms⟩

omit hp in
/-- The value of a node is one that a variable of its sort ranges over. -/
theorem den_ranges {i : Nat} {s : Srt} (h : p.sortOf i = some s) : Ranges M s.toSmt (p.den M i) :=
  (spec_and_ranges hM i s h).2.2

omit hp in
/-- The value of a node has the node's sort. -/
theorem typeof_den {i : Nat} {s : Srt} (h : p.sortOf i = some s) :
    __smtx_typeof_value (p.den M i) = s.toSmt :=
  (p.den_ranges hM h).1

/-- The value of a node meets the specification of its operator. -/
theorem spec {i : Nat} (hi : i < p.nodes.size) :
    p.nodes[i].op.Spec (p.nodes[i].args.map (p.den M)) (p.den M i) := by
  obtain ⟨s, hs⟩ := exists_sortOf hp hi
  exact (spec_and_ranges hM i s hs).2.1

end Problem

/-! ## Operators on real numbers -/

theorem spec_realAdd {us : List SmtValue} {w : SmtValue} (h : Op.Spec .realAdd us w) :
    ∃ x y : ℝ, us = [.Real x, .Real y] ∧ w = .Real (x + y) := by cases h; exact ⟨_, _, rfl, rfl⟩

theorem spec_realMul {us : List SmtValue} {w : SmtValue} (h : Op.Spec .realMul us w) :
    ∃ x y : ℝ, us = [.Real x, .Real y] ∧ w = .Real (x * y) := by cases h; exact ⟨_, _, rfl, rfl⟩

theorem spec_realLe {us : List SmtValue} {w : SmtValue} (h : Op.Spec .realLe us w) :
    ∃ (x y : ℝ) (b : Bool), us = [.Real x, .Real y] ∧ w = .Boolean b ∧ (b = true ↔ x ≤ y) := by
  cases h with | realLe h => exact ⟨_, _, _, rfl, rfl, h⟩

theorem spec_realDiv {us : List SmtValue} {w : SmtValue} (h : Op.Spec .realDiv us w) :
    ∃ x y z : ℝ, us = [.Real x, .Real y] ∧ w = .Real z ∧ (y ≠ 0 → z = x / y) := by
  cases h with | realDiv h => exact ⟨_, _, _, rfl, rfl, h⟩

theorem spec_toReal {us : List SmtValue} {w : SmtValue} (h : Op.Spec .toReal us w) :
    ∃ n : Int, us = [.Numeral n] ∧ w = .Real n := by cases h; exact ⟨_, rfl, rfl⟩

theorem spec_floor {us : List SmtValue} {w : SmtValue} (h : Op.Spec .floor us w) :
    ∃ x : ℝ, us = [.Real x] ∧ w = .Numeral ⌊x⌋ := by cases h; exact ⟨_, rfl, rfl⟩

end Eremos
