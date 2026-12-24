import Eremos.Quantifier
import EremosProofs.Equality
import EremosProofs.Model

/-!
# Instances of quantifiers are sound

`Instance.covers_sound`: in every model, a quantifier is false or its instance is true. A
variable gets a value by changing the model (`push`), so everything here is about several
models that differ only in the values of variables.
-/

namespace Eremos

open Smtm SmtEval

/-! ## Variables -/

def boundKey (x : Nat × Srt) : SmtModelKey := ⟨true, boundName x.1, x.2.toSmt⟩

theorem boundKey_inj {x y : Nat × Srt} (h : boundKey x = boundKey y) : x = y := by
  simp only [boundKey, SmtModelKey.mk.injEq, true_and] at h
  have := congrArg List.length h.1
  simp only [boundName, List.length_replicate] at this
  exact Prod.ext this (Srt.toSmt_inj h.2)

def push (M : SmtModel) (x : Nat × Srt) (v : SmtValue) : SmtModel :=
  native_model_push M (boundName x.1) x.2.toSmt v

theorem push_values (M : SmtModel) (x : Nat × Srt) (v : SmtValue) (k : SmtModelKey) :
    (push M x v).values k = if k = boundKey x then v else M.values k := rfl

theorem push_similar (M : SmtModel) (x : Nat × Srt) (v : SmtValue) : Similar (push M x v) M := by
  refine ⟨fun n T => ?_, rfl, rfl⟩
  simp [native_model_lookup, push_values, model_key, boundKey]

theorem Similar.symm {M N : SmtModel} (h : Similar M N) : Similar N M :=
  ⟨fun x T => (h.values x T).symm, h.funs.symm, h.sorts.symm⟩

theorem Similar.trans {L M N : SmtModel} (h : Similar L M) (h' : Similar M N) : Similar L N :=
  ⟨fun x T => (h.values x T).trans (h'.values x T), h.funs.trans h'.funs, h.sorts.trans h'.sorts⟩

theorem Similar.push {M N : SmtModel} (h : Similar M N) (x : Nat × Srt) (v : SmtValue) :
    Similar (push M x v) (push N x v) :=
  (push_similar M x v).trans (h.trans (push_similar N x v).symm)

theorem push_wf {M : SmtModel} (hM : model_wf M) {x : Nat × Srt} {v : SmtValue}
    (hv : Ranges M x.2.toSmt v) : model_wf (push M x v) := by
  refine ⟨fun b n T hT => ?_, fun b n T hT => ?_, hM.2.2.1, hM.2.2.2⟩
  · rw [push_values]
    split
    · next h => cases h; exact hv.1
    · exact hM.1 b n T hT
  · rw [push_values]
    split
    · exact hv.2
    · exact hM.2.1 b n T hT

/-! ## What binders say -/

theorem eval_forall (M : SmtModel) (n : native_String) (T : SmtType) (t : SmtTerm) :
    (∃ b, __smtx_model_eval M (.forall n T t) = .Boolean b) ∧
    (__smtx_model_eval M (.forall n T t) = .Boolean true ↔
      ∀ v, Ranges M T v → __smtx_model_eval (native_model_push M n T v) t = .Boolean true) := by
  simp only [__smtx_model_eval, Ranges, and_imp]
  split
  · next h => exact ⟨⟨_, rfl⟩, by simpa using h⟩
  · next h => exact ⟨⟨_, rfl⟩, by simpa using h⟩

/-- A binder has the same value in two models if its body does, for every value of the
variable. -/
theorem eval_binder_congr {M N : SmtModel} (hMN : Similar M N) {op : Op} {x : Nat × Srt}
    (hop : op.binds = some x) {t u : SmtTerm}
    (h : ∀ v, __smtx_model_eval (push M x v) t = __smtx_model_eval (push N x v) u) :
    __smtx_model_eval M (op.toSmt [t]) = __smtx_model_eval N (op.toSmt [u]) := by
  cases op <;> simp only [Op.binds, Option.some.injEq, reduceCtorEq] at hop
  · next l s =>
    subst hop
    have h : ∀ v, __smtx_model_eval (native_model_push M (boundName l) s.toSmt v) t =
      __smtx_model_eval (native_model_push N (boundName l) s.toSmt v) u := h
    simp only [Op.toSmt]
    obtain ⟨⟨b, hb⟩, hM⟩ := eval_forall M (boundName l) s.toSmt t
    obtain ⟨⟨c, hc⟩, hN⟩ := eval_forall N (boundName l) s.toSmt u
    have : b = true ↔ c = true := by
      rw [hb, SmtValue.Boolean.injEq] at hM
      rw [hc, SmtValue.Boolean.injEq] at hN
      rw [hM, hN]
      simp only [Ranges, hMN.sorts, h]
    rw [hb, hc]
    cases b <;> cases c <;> simp_all
  · next l s =>
    subst hop
    have h : ∀ v, __smtx_model_eval (native_model_push M (boundName l) s.toSmt v) t =
      __smtx_model_eval (native_model_push N (boundName l) s.toSmt v) u := h
    simp only [Op.toSmt, eval_choice, hMN.sorts, __smtx_model_eval, h]

/-! ## Terms -/

section

variable {p : Problem} (hp : p.wellFormed = true)
include hp

theorem args_lt {i : Nat} (hi : i < p.nodes.size) : ∀ a ∈ p.nodes[i].args, a < i := by
  intro a ha
  obtain ⟨s, hs⟩ := Problem.exists_sortOf hp hi
  obtain ⟨_, _, _, hargs⟩ := Problem.sortOf_node hs
  obtain ⟨_, _, h⟩ := Problem.exists_of_mem hargs a ha
  exact h.1

/-- A binder has one argument, which is Boolean. -/
theorem binder_args {i : Nat} (hi : i < p.nodes.size) {x : Nat × Srt}
    (hx : p.nodes[i].op.binds = some x) :
    ∃ a, p.nodes[i].args = [a] ∧ a < i ∧ p.sortOf a = some .bool := by
  obtain ⟨s, hs⟩ := Problem.exists_sortOf hp hi
  obtain ⟨_, ss, hop, hargs⟩ := Problem.sortOf_node hs
  generalize p.nodes[i].op = op at hx hop
  generalize p.nodes[i].args = args at hargs
  have hss : ss = [.bool] := by
    cases op <;> simp only [Op.binds, Option.some.injEq, reduceCtorEq] at hx <;>
      unfold Op.sort at hop <;> split at hop <;> simp_all
  subst hss
  cases hargs with
  | cons h h' => cases h'; exact ⟨_, rfl, h⟩

theorem den_binder {M : SmtModel} {i a : Nat} (hi : i < p.nodes.size)
    (ha : p.nodes[i].args = [a]) :
    p.den M i = __smtx_model_eval M (p.nodes[i].op.toSmt [p.term a]) := by
  rw [den_node hp hi, ha]; rfl

/-! ### Free variables -/

/-- The models differ at most in variables that are not in the list. -/
def AgreeOn (l : List (Nat × Srt)) (M N : SmtModel) : Prop :=
  Similar M N ∧ ∀ x ∈ l, M.values (boundKey x) = N.values (boundKey x)

omit hp in
theorem mem_unions {free : Nat → List (Nat × Srt)} {x : Nat × Srt} : ∀ (args : List Nat)
    (acc : List (Nat × Srt)), x ∈ (args.map free).foldl
      (fun all vars => vars.foldl (fun l v => l.insert v) all) acc ↔
        x ∈ acc ∨ ∃ a ∈ args, x ∈ free a := by
  have inner : ∀ (vars acc : List (Nat × Srt)),
      x ∈ vars.foldl (fun l v => l.insert v) acc ↔ x ∈ acc ∨ x ∈ vars := by
    intro vars
    induction vars with
    | nil => simp
    | cons v vars ih => intro acc; rw [List.foldl_cons, ih, List.mem_insert_iff, List.mem_cons]; tauto
  intro args
  induction args with
  | nil => simp
  | cons a args ih =>
    intro acc
    rw [List.map_cons, List.foldl_cons, ih, inner]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

omit hp in
theorem free_of_ne_var {op : Op} (h : ∀ l s, op ≠ .var l s) (args : List (List (Nat × Srt))) :
    op.free args =
      let all := args.foldl (fun all vars => vars.foldl (fun l v => l.insert v) all) []
      match op.binds with
      | some v => all.filter (· != v)
      | none => all := by
  cases op <;> first | rfl | exact absurd rfl (h _ _)

/-- The variables of a node are its own, or those of its arguments that it does not bind. -/
theorem mem_free {i : Nat} (hi : i < p.nodes.size) :
    (∀ l s, p.nodes[i].op = .var l s → (l, s) ∈ p.free.getD i []) ∧
    ((∀ l s, p.nodes[i].op ≠ .var l s) → ∀ a ∈ p.nodes[i].args, ∀ x ∈ p.free.getD a [],
      p.nodes[i].op.binds = some x ∨ x ∈ p.free.getD i []) := by
  have h : p.free.getD i [] =
      p.nodes[i].op.free (p.nodes[i].args.map fun a => p.free.getD a []) := by
    refine (Problem.fold_getD p Op.free i hi).trans (congrArg _ (List.map_congr_left fun a ha => ?_))
    rw [ite_eq_left (args_lt hp hi a ha)]
    rfl
  constructor
  · intro l s hop
    rw [h, hop]
    simp [Op.free]
  · intro hvar a ha x hx
    have hmem := (mem_unions (free := fun a => p.free.getD a []) (x := x) p.nodes[i].args []).2
      (.inr ⟨a, ha, hx⟩)
    rw [h, free_of_ne_var hvar]
    dsimp only
    cases hb : p.nodes[i].op.binds with
    | none => exact .inr hmem
    | some v =>
      by_cases hxv : x = v
      · subst hxv; exact .inl rfl
      · exact .inr (List.mem_filter.2 ⟨hmem, by simpa using hxv⟩)

/-- The value of a term depends only on its variables. -/
theorem den_agree {i : Nat} (hi : i < p.nodes.size) : ∀ {M N : SmtModel},
    AgreeOn (p.free.getD i []) M N → p.den M i = p.den N i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro M N h
    obtain ⟨hvar, hargs⟩ := mem_free hp hi
    by_cases hv : ∃ l s, p.nodes[i].op = .var l s
    · obtain ⟨l, s, hop⟩ := hv
      rw [den_node hp hi, den_node hp hi, hop]
      generalize p.nodes[i].args.map p.term = ts
      cases ts with
      | nil => simp only [Op.toSmt, __smtx_model_eval]; exact h.2 _ (hvar l s hop)
      | cons => simp only [Op.toSmt, __smtx_model_eval]
    · have hv : ∀ l s, p.nodes[i].op ≠ .var l s := fun l s h => hv ⟨l, s, h⟩
      have hargs := hargs hv
      cases hb : p.nodes[i].op.binds with
      | none =>
        refine den_congr hp h.1 hi hi rfl hb (.inr hv) (List.map_congr_left fun a ha => ?_)
        refine ih a (args_lt hp hi a ha) (Nat.lt_trans (args_lt hp hi a ha) hi) ⟨h.1, fun x hx => ?_⟩
        exact h.2 x ((hargs a ha x hx).resolve_left (by simp [hb]))
      | some x =>
        obtain ⟨a, ha, hlt, _⟩ := binder_args hp hi hb
        rw [den_binder hp hi ha, den_binder hp hi ha]
        refine eval_binder_congr h.1 hb fun v => ?_
        refine ih a hlt (Nat.lt_trans hlt hi) ⟨h.1.push x v, fun y hy => ?_⟩
        rw [push_values, push_values]
        split
        · rfl
        · next hne =>
          refine h.2 y ((hargs a (by simp [ha]) y hy).resolve_left fun hxy => hne ?_)
          rw [hb, Option.some.injEq] at hxy
          rw [hxy]

/-- The value of a term without variables is the same in similar models. -/
theorem den_closed {i : Nat} (hi : i < p.nodes.size) (h : p.free.getD i [] = []) {M N : SmtModel}
    (hMN : Similar M N) : p.den M i = p.den N i :=
  den_agree hp hi ⟨hMN, by simp [h]⟩

/-! ### Putting terms for variables -/

/-- Give several variables values, one after the other. -/
def pushes (M : SmtModel) : List ((Nat × Srt) × SmtValue) → SmtModel
  | [] => M
  | (x, v) :: l => pushes (push M x v) l

/-- The values in `M` of the terms for the variables. -/
noncomputable def Env.values (p : Problem) (M : SmtModel) (env : Env) :
    List ((Nat × Srt) × SmtValue) := env.map fun (x, t) => (x, p.den M t)

/-- The variables are different, and their terms have no variables. -/
def Env.Good (p : Problem) : Env → Prop
  | [] => True
  | (x, t) :: env => t < p.nodes.size ∧ p.free.getD t [] = [] ∧ env.lookup x = none ∧ Env.Good p env

omit hp in
theorem pushes_similar (l : List ((Nat × Srt) × SmtValue)) : ∀ M, Similar (pushes M l) M := by
  induction l with
  | nil => exact Similar.refl
  | cons e l ih => exact fun M => (ih _).trans (push_similar M _ _)

omit hp in
theorem lookup_values (M : SmtModel) (env : Env) (x : Nat × Srt) :
    (env.values p M).lookup x = (env.lookup x).map (p.den M) := by
  induction env with
  | nil => rfl
  | cons e env ih =>
    change ((e.1, p.den M e.2) :: Env.values p M env).lookup x = _
    rw [List.lookup_cons, List.lookup_cons, ih]
    cases x == e.1 <;> rfl

omit hp in
theorem pushes_other {x : Nat × Srt} (l : List ((Nat × Srt) × SmtValue)) : ∀ M,
    l.lookup x = none → (pushes M l).values (boundKey x) = M.values (boundKey x) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons e l ih =>
    intro M h
    rw [List.lookup_cons] at h
    split at h
    · simp at h
    · next hne =>
      rw [pushes, ih _ h, push_values, ite_eq_right]
      intro hx
      rw [boundKey_inj hx] at hne
      simp at hne

omit hp in
theorem push_pushes {x : Nat × Srt} {v : SmtValue} (l : List ((Nat × Srt) × SmtValue)) : ∀ M,
    l.lookup x = none → push (pushes M l) x v = pushes (push M x v) l := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons e l ih =>
    intro M h
    rw [List.lookup_cons] at h
    split at h
    · simp at h
    · next hne =>
      rw [pushes, ih _ h, pushes]
      congr 1
      simp only [push, native_model_push, SmtModel.mk.injEq, and_self, and_true]
      funext k
      have hkey : boundKey x ≠ boundKey e.1 := fun hx => by
        rw [boundKey_inj hx] at hne; simp at hne
      simp only [boundKey, ne_eq] at hkey
      split
      · next hk => subst hk; simp [hkey]
      · rfl

/-- Values of terms without variables do not change with a variable. -/
theorem values_push {env : Env} (henv : env.Good p) {M N : SmtModel} (hMN : Similar M N) :
    env.values p M = env.values p N := by
  induction env with
  | nil => rfl
  | cons e env ih =>
    simp only [Env.values, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and] at ih ⊢
    exact ⟨den_closed hp henv.1 henv.2.1 hMN, ih henv.2.2.2⟩

omit hp in
theorem value_of_lookup {env : Env} (henv : env.Good p) {x : Nat × Srt} {t : Nat}
    (h : env.lookup x = some t) (L : SmtModel) : ∀ M,
    (pushes M (env.values p L)).values (boundKey x) = p.den L t := by
  induction env with
  | nil => simp at h
  | cons e env ih =>
    intro M
    rw [List.lookup_cons] at h
    simp only [Env.values, List.map_cons, pushes]
    split at h
    · next hx =>
      simp only [Option.some.injEq] at h
      subst h
      rw [beq_iff_eq.1 hx]
      refine (pushes_other (Env.values p L env) _ ?_).trans (by simp [push_values])
      rw [lookup_values, henv.2.2.1]; rfl
    · exact ih henv.2.2.2 h _

/-- Node `b` has the value of node `a` when the variables have the values of the terms. -/
def Becomes (p : Problem) (env : Env) (a b : Nat) : Prop :=
  ∀ M, p.den (pushes M (env.values p M)) a = p.den M b

theorem becomes_sound {env : Env} (henv : env.Good p) {done : Std.HashMap Nat Nat}
    (hdone : ∀ a b, done[a]? = some b → Becomes p env a b) {a b : Nat}
    (h : becomes p p.free env done a b = true) : Becomes p env a b := by
  intro M
  have hsim := pushes_similar (env.values p M) M
  unfold becomes at h
  split at h
  · next m n hm hn =>
    obtain ⟨ha, rfl⟩ := Array.getElem?_eq_some_iff.1 hm
    obtain ⟨hb, rfl⟩ := Array.getElem?_eq_some_iff.1 hn
    split at h
    · next hab =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.isNone_iff_eq_none] at hab
      obtain ⟨rfl, hfree⟩ := hab
      refine den_agree hp ha ⟨hsim, fun x hx => pushes_other _ _ ?_⟩
      rw [lookup_values, hfree x hx]; rfl
    · split at h
      · next l s hop =>
        rw [den_node hp ha, hop]
        have hargs : p.nodes[a].args = [] := by
          obtain ⟨s', hs⟩ := Problem.exists_sortOf hp ha
          obtain ⟨_, ss, hs, hargs⟩ := Problem.sortOf_node hs
          rw [hop] at hs
          cases ss with
          | nil => exact List.forall₂_nil_right_iff.1 hargs
          | cons => simp [Op.sort] at hs
        simp only [hargs, List.map_nil, Op.toSmt, __smtx_model_eval]
        exact value_of_lookup henv (by simpa using h) M M
      · next hvar =>
        have hvar : ∀ l s, p.nodes[a].op ≠ .var l s := fun l s h => hvar l s h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hop, hbinds⟩, hlen⟩, hargs⟩ := h
        have hall : ∀ N, List.map (p.den (pushes N (env.values p N))) p.nodes[a].args =
            List.map (p.den N) p.nodes[b].args := by
          intro N
          generalize p.nodes[a].args = as at hlen hargs
          generalize p.nodes[b].args = bs at hlen hargs
          induction as generalizing bs with
          | nil => cases bs <;> simp_all
          | cons x as ih =>
            cases bs with
            | nil => simp at hlen
            | cons y bs =>
              simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, List.length_cons,
                Nat.add_right_cancel_iff, beq_iff_eq] at hlen hargs
              rw [List.map_cons, List.map_cons, hdone x y hargs.1 N, ih bs hlen hargs.2]
        cases hx : p.nodes[a].op.binds with
        | none => exact den_congr hp hsim ha hb hop hx (.inr hvar) (hall M)
        | some x =>
          obtain ⟨c, hc, _, _⟩ := binder_args hp ha hx
          obtain ⟨d, hd, _, _⟩ := binder_args hp hb (hop ▸ hx)
          rw [den_binder hp ha hc, den_binder hp hb hd, ← hop]
          refine eval_binder_congr hsim hx fun v => ?_
          have hlook : (env.values p M).lookup x = none := by
            rw [hx, Option.all_some, Option.isNone_iff_eq_none] at hbinds
            rw [lookup_values, hbinds]; rfl
          have := hall (push M x v)
          rw [hc, hd, values_push hp henv (push_similar M x v)] at this
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
          rw [push_pushes _ _ hlook]
          exact this
  · simp at h

theorem substitution_sound {env : Env} (henv : env.Good p) {pairs : List (Nat × Nat)} :
    ∀ {done result : Std.HashMap Nat Nat}, (∀ a b, done[a]? = some b → Becomes p env a b) →
      substitution p p.free env pairs done = some result →
      ∀ a b, result[a]? = some b → Becomes p env a b := by
  induction pairs with
  | nil => intro done result hdone h; cases h; exact hdone
  | cons e pairs ih =>
    intro done result hdone h
    simp only [substitution] at h
    split at h
    · next hbec =>
      refine ih (fun a b hab => ?_) h
      rw [Std.HashMap.getElem?_insert] at hab
      split at hab
      · next hx =>
        simp only [beq_iff_eq, Option.some.injEq] at hx hab
        subst hx hab
        exact becomes_sound hp henv hdone hbec
      · exact hdone a b hab
    · simp at h

/-! ### Canonical values -/

/-- The sorts whose values are all canonical because of their type. -/
def Srt.isBasic : Srt → Bool
  | .bool | .int | .real | .word _ => true
  | .declared _ | .datatype _ => false

omit hp in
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

/-- The value of a node is one that a variable of its sort ranges over. -/
theorem den_ranges {M : SmtModel} (hM : model_wf M) {i : Nat} {s : Srt}
    (h : p.sortOf i = some s) : Ranges M s.toSmt (p.den M i) := by
  induction i using Nat.strongRecOn generalizing s with
  | ind i ih =>
    have ht := p.typeof_den hM h
    refine ⟨ht, ?_⟩
    cases s with
    | bool => obtain ⟨b, hb⟩ := eq_boolean_of_typeof ht; simp [hb, __smtx_value_canonical]
    | int => obtain ⟨n, hn⟩ := eq_numeral_of_typeof ht; simp [hn, __smtx_value_canonical]
    | real => obtain ⟨x, hx⟩ := eq_real_of_typeof ht; simp [hx, __smtx_value_canonical]
    | word w =>
      obtain ⟨n, hlt, hn⟩ := eq_wordValue_of_typeof ht
      rw [hn]
      simp only [__smtx_value_canonical, native_ite, native_zleq, native_zeq,
        native_mod_total, pow2_natCast, ← Int.natCast_mod, Nat.mod_eq_of_lt hlt]
      simp
    | declared _ | datatype _ =>
      obtain ⟨hi, ss, hop, hargs⟩ := Problem.sortOf_node h
      rw [den_node hp hi]
      exact Op.canonical hM hop rfl
        (List.forall₂_map_left_iff.2 (hargs.imp fun a t h => ih a h.1 h.2))

/-! ### Instances -/

omit hp in
theorem peel_good {ts : List Nat} : ∀ {q body : Nat} {env : Env},
    peel p p.sorts p.free q ts = some (body, env) → env.Good p ∧
      ∀ e ∈ env, p.sortOf e.2 = some e.1.2 := by
  induction ts with
  | nil => intro q body env h; cases h; exact ⟨trivial, by simp⟩
  | cons t ts ih =>
    intro q body env h
    simp only [peel] at h
    split at h
    · split at h
      · next rest env' hpeel =>
        split at h
        · next hall =>
          cases h
          obtain ⟨hgood, hsorts⟩ := ih hpeel
          have ht : p.sortOf t = some _ := hall.1
          obtain ⟨hlt, _⟩ := Problem.sortOf_node ht
          refine ⟨⟨hlt, hall.2.1, hall.2.2, hgood⟩, ?_⟩
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨ht, hsorts⟩
        · simp at h
      · simp at h
    · simp at h

/-- If a quantifier is true, what is left of it is true for the values of the terms. -/
theorem peel_sound {M : SmtModel} (hM : model_wf M) {ts : List Nat} : ∀ {q body : Nat} {env : Env}
    {N : SmtModel}, Similar N M → peel p p.sorts p.free q ts = some (body, env) →
      p.den N q = .Boolean true → p.den (pushes N (env.values p M)) body = .Boolean true := by
  induction ts with
  | nil => intro q body env N _ h hq; cases h; exact hq
  | cons t ts ih =>
    intro q body env N hN h hq
    have hsorts := (peel_good h).2
    simp only [peel] at h
    split at h
    · next l s b hn =>
      obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
      split at h
      · next rest env' hpeel =>
        split at h
        · cases h
          have ht := den_ranges hp hM (hsorts _ (List.mem_cons_self ..))
          rw [den_binder hp hi (a := b) (by rw [hn]), hn] at hq
          have := ((eval_forall N (boundName l) s.toSmt (p.term b)).2.1 hq) (p.den M t)
            ⟨ht.1, by rw [hN.sorts]; exact ht.2⟩
          exact ih (N := push N (l, s) (p.den M t)) ((push_similar N (l, s) _).trans hN) hpeel this
        · simp at h
      · simp at h
    · simp at h

/-- A witness makes the body false if anything does. -/
theorem witness_sound {M : SmtModel} (hM : model_wf M) {q t l b : Nat} {s : Srt}
    (hq : p.nodes[q]? = some ⟨.forall l s, [b]⟩) (ht : p.nodes[t]? = some ⟨.witness l s, [b]⟩)
    (h : p.den M q = .Boolean false) : p.den (push M (l, s) (p.den M t)) b = .Boolean false := by
  obtain ⟨hi, hq⟩ := Array.getElem?_eq_some_iff.1 hq
  obtain ⟨hj, ht⟩ := Array.getElem?_eq_some_iff.1 ht
  obtain ⟨b', hb, _, hsort⟩ := binder_args hp hi (x := (l, s)) (by rw [hq]; rfl)
  obtain rfl : b' = b := by rw [hq] at hb; simpa using hb.symm
  rw [den_binder hp hi (a := b') (by rw [hq]), hq] at h
  have hnot : ¬ ∀ v, Ranges M s.toSmt v →
      __smtx_model_eval (native_model_push M (boundName l) s.toSmt v) (p.term b') = .Boolean true := by
    rw [← (eval_forall M (boundName l) s.toSmt (p.term b')).2]
    intro h'
    exact absurd (h.symm.trans h') (by simp)
  have hbool : ∀ v, Ranges M s.toSmt v → ∃ c, p.den (push M (l, s) v) b' = .Boolean c := fun v hv =>
    eq_boolean_of_typeof (p.typeof_den (push_wf hM (x := (l, s)) hv) hsort)
  have hex : ∃ v, __smtx_typeof_value v = s.toSmt ∧ __smtx_value_canonical M.usortDom v = true ∧
      __smtx_model_eval (native_model_push M (boundName l) s.toSmt v) (.not (p.term b')) =
        .Boolean true := by
    simp only [not_forall] at hnot
    obtain ⟨v, hv, hne⟩ := hnot
    refine ⟨v, hv.1, hv.2, ?_⟩
    obtain ⟨c, hc⟩ := hbool v hv
    have hc : __smtx_model_eval (native_model_push M (boundName l) s.toSmt v) (p.term b') =
      .Boolean c := hc
    simp only [__smtx_model_eval, hc]
    cases c
    · rfl
    · exact absurd hc hne
  have hvalue : p.den M t = hex.choose := by
    rw [den_binder hp hj (a := b') (by rw [ht]), ht]
    simp only [Op.toSmt, eval_choice]
    unfold pick
    exact dite_eq_left hex
  have hspec := hex.choose_spec
  rw [← hvalue] at hspec
  obtain ⟨c, hc⟩ := hbool _ ⟨hspec.1, hspec.2.1⟩
  rw [hc]
  have hc : __smtx_model_eval (native_model_push M (boundName l) s.toSmt (p.den M t)) (p.term b') =
    .Boolean c := hc
  have h3 := hspec.2.2
  simp only [__smtx_model_eval, hc] at h3
  cases c
  · rfl
  · simp [__smtx_model_eval_not, native_not] at h3

/-- In every model, a cover of an instance has a member that is right. -/
theorem Instance.covers_sound {M : SmtModel} (hM : model_wf M) (i : Instance) :
    ∀ c ∈ i.covers p p.sorts p.free, ∃ l ∈ c, p.den M l.1 = .Boolean l.2 := by
  unfold Instance.covers
  split
  · simp
  · next body env hpeel =>
    have hgood := (peel_good hpeel).1
    split
    · simp
    · next done hdone =>
      split
      · simp
      · next hres =>
        rw [not_or, not_not] at hres
        have hbec := substitution_sound hp hgood (by simp) hdone body i.result hres.2 M
        have hbool : ∃ b, p.den M i.quantifier = .Boolean b := by
          cases hts : i.terms with
          | nil => exact absurd hts hres.1
          | cons t ts =>
            rw [hts] at hpeel
            simp only [peel] at hpeel
            split at hpeel
            · next l s b hn =>
              obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
              rw [den_binder hp hi (a := b) (by rw [hn]), hn]
              exact (eval_forall M (boundName l) s.toSmt (p.term b)).1
            · simp at hpeel
        obtain ⟨b, hb⟩ := hbool
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · cases b
          · exact ⟨_, List.mem_cons_self .., hb⟩
          · refine ⟨(i.result, true), by simp, ?_⟩
            rw [← hbec]
            exact peel_sound hp hM (.refl M) hpeel hb
        · split at hc
          · next hwit =>
            rw [List.mem_singleton.1 hc]
            cases b
            · refine ⟨(i.result, false), by simp, ?_⟩
              rw [← hbec]
              unfold Instance.isWitness at hwit
              split at hwit
              · next l s a t hq hts =>
                rw [hts] at hpeel
                simp only [peel, hq] at hpeel
                split at hpeel
                · cases hpeel
                  exact witness_sound hp hM hq (beq_iff_eq.1 hwit) hb
                · simp at hpeel
              · simp at hwit
            · exact ⟨_, List.mem_cons_self .., hb⟩
          · simp at hc

end

end Eremos
