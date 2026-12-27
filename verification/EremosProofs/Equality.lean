import Eremos.Equality
import EremosProofs.Rules

/-!
# Links give equal values

`Goal.implied_sound`: what links imply is true in every model whose values are in the cell.
-/

namespace Eremos

open Smtm SmtEval

/-- What an equation says. -/
theorem spec_eq {us : List SmtValue} {w : SmtValue} (h : Op.Spec .eq us w) :
    ∃ x y b, us = [x, y] ∧ w = .Boolean b ∧ (b = true ↔ x = y) := by
  cases h with | eq _ hb => exact ⟨_, _, _, rfl, rfl, hb⟩

/-- The sides of an equation have the same type. -/
theorem spec_eq_typeof {x y w : SmtValue} (h : Op.Spec .eq [x, y] w) :
    __smtx_typeof_value x = __smtx_typeof_value y := by
  cases h with | eq h => exact h

theorem spec_mul {us : List SmtValue} {w : SmtValue} (h : Op.Spec .mul us w) :
    ∃ x y : Int, us = [.Numeral x, .Numeral y] ∧ w = .Numeral (x * y) := by
  cases h; exact ⟨_, _, rfl, rfl⟩

theorem spec_read {us : List SmtValue} {w : SmtValue} (h : Op.Spec .read us w) :
    ∃ m i, us = [.Map m, i] ∧ w = __smtx_map_lookup m i := by cases h; exact ⟨_, _, rfl, rfl⟩

theorem spec_member {us : List SmtValue} {w : SmtValue} (h : Op.Spec .member us w) :
    ∃ m x, ∃ b : Bool, us = [.Set m, x] ∧ w = .Boolean b ∧ __smtx_map_lookup m x = .Boolean b := by
  cases h with | member h => exact ⟨_, _, _, rfl, rfl, h⟩

theorem spec_emptySet {s : Srt} {us : List SmtValue} {w : SmtValue} (h : Op.Spec (.emptySet s) us w) :
    ∃ m, w = .Set m ∧ ∀ x, __smtx_map_lookup m x = .Boolean false := by
  cases h with | emptySet _ h => exact ⟨_, rfl, h⟩

/-- What `distinct` says about two of its arguments. -/
theorem spec_distinct {us : List SmtValue} {w : SmtValue} (h : Op.Spec .distinct us w) :
    ∃ b : Bool, w = .Boolean b ∧ ∀ (i j : Nat) (x y : SmtValue), us[i]? = some x →
      us[j]? = some y → i ≠ j → x = y → b = false := by
  cases h with
  | distinct hb =>
    refine ⟨_, rfl, fun i j x y hx hy hij hxy => ?_⟩
    subst hxy
    rw [← Bool.not_eq_true, hb, List.pairwise_iff_getElem]
    intro h
    obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hj, hy⟩ := List.getElem?_eq_some_iff.1 hy
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact h i j hi hj hlt (hx.trans hy.symm)
    · exact h j i hj hi hlt (hy.trans hx.symm)

/-- What an application of a constructor says. -/
theorem spec_construct {d : Datatype} {c : Nat} {us : List SmtValue} {w : SmtValue}
    (h : Op.Spec (.construct d c) us w) :
    w = d.built c us ∧ ∃ ss, d.fields c = some ss ∧ Typed us ss := by
  cases h with | construct h hus => exact ⟨rfl, _, h, hus⟩

/-- What a selector says about values that its constructor builds. -/
theorem spec_select {d : Datatype} {c k : Nat} {us : List SmtValue} {w : SmtValue}
    (h : Op.Spec (.select d c k) us w) :
    ∃ u v, us = [u] ∧ w = v ∧ ∀ vs, u = d.built c vs → vs[k]? = some v := by
  cases h with | select _ _ _ _ h => exact ⟨_, _, rfl, rfl, h⟩

/-- The models give everything but bound variables the same value. -/
structure Similar (M N : SmtModel) : Prop where
  values : ∀ x T, native_model_lookup M x T = native_model_lookup N x T
  funs : M.nativeFuns = N.nativeFuns
  sorts : M.usortDom = N.usortDom

theorem Similar.refl (M : SmtModel) : Similar M M := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Similar.apply {M N : SmtModel} (h : Similar M N) (f x : SmtValue) :
    __smtx_model_eval_apply M f x = __smtx_model_eval_apply N f x := by
  unfold __smtx_model_eval_apply native_eval_fun_apply model_fun_lookup
  rw [h.funs]

theorem Similar.select {M N : SmtModel} (h : Similar M N) (s : native_String)
    (dd : SmtDatatypeDecl) (c k : Nat) (x : SmtValue) :
    __smtx_model_eval_dt_sel M s dd c k x = __smtx_model_eval_dt_sel N s dd c k x := by
  unfold __smtx_model_eval_dt_sel
  rw [h.values, h.apply]

theorem Similar.difference {M N : SmtModel} (h : Similar M N) (a b : SmtValue) :
    __smtx_map_diff M a b = __smtx_map_diff N a b := by
  unfold __smtx_map_diff
  rw [h.sorts]

-- There is a case for each operator and number of arguments.
set_option maxHeartbeats 400000 in
/-- The value of a term without binders depends only on the values of its arguments. -/
theorem Op.eval_congr {M N : SmtModel} (hMN : Similar M N) {op : Op} (hbinds : op.binds = none)
    (hvar : M = N ∨ ∀ l s, op ≠ .var l s) {ts us : List SmtTerm}
    (h : ts.map (__smtx_model_eval M) = us.map (__smtx_model_eval N)) :
    __smtx_model_eval M (op.toSmt ts) = __smtx_model_eval N (op.toSmt us) := by
  by_cases hdistinct : op = .distinct
  · subst hdistinct
    simp only [Op.toSmt, eval_distinct, h]
  by_cases hop : (∃ f ps s, op = .apply f ps s) ∨ ∃ d c, op = .construct d c
  · have key : ∀ (ts us : List SmtTerm) (f g : SmtTerm),
        ts.map (__smtx_model_eval M) = us.map (__smtx_model_eval N) →
        (∀ s d i j, f ≠ .DtSel s d i j) → (∀ s d i, f ≠ .DtTester s d i) →
        (∀ s d i j, g ≠ .DtSel s d i j) → (∀ s d i, g ≠ .DtTester s d i) →
        __smtx_model_eval M f = __smtx_model_eval N g →
        __smtx_model_eval M (ts.foldl .Apply f) = __smtx_model_eval N (us.foldl .Apply g) := by
      intro ts
      induction ts with
      | nil => intro us f g h _ _ _ _ hfg; cases us <;> simp_all
      | cons t ts ih =>
        intro us f g h hf hf' hg hg' hfg
        cases us with
        | nil => simp at h
        | cons u us =>
          simp only [List.map_cons, List.cons.injEq] at h
          refine ih us _ _ h.2 (by simp) (by simp) (by simp) (by simp) ?_
          rw [eval_apply hf hf', eval_apply hg hg', h.1, hfg, hMN.apply]
    rcases hop with ⟨f, ps, s, rfl⟩ | ⟨d, c, rfl⟩ <;> simp only [Op.toSmt]
    · exact key ts us _ _ h (by simp) (by simp) (by simp) (by simp)
        (by simp only [__smtx_model_eval, hMN.values])
    · exact key ts us _ _ h (by simp) (by simp) (by simp) (by simp)
        (by simp only [__smtx_model_eval])
  · have hlen : ts.length = us.length := by simpa using congrArg List.length h
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ts⟩⟩⟩⟩ := ts <;>
      obtain _ | ⟨a', _ | ⟨b', _ | ⟨c', _ | ⟨d', us⟩⟩⟩⟩ := us <;>
      simp only [List.length_cons, List.length_nil] at hlen <;> try omega
    all_goals
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      cases op <;> first
        | (simp only [Op.toSmt, __smtx_model_eval]; done)
        | exact absurd rfl hdistinct
        | exact absurd (.inl ⟨_, _, _, rfl⟩) hop
        | exact absurd (.inr ⟨_, _, rfl⟩) hop
        | (rcases hvar with rfl | hvar
           · simp only [Op.toSmt, __smtx_model_eval]
           · exact absurd rfl (hvar _ _))
        | (simp [Op.binds] at hbinds; done)
        | (simp only [Op.toSmt, __smtx_model_eval, h, hMN.values, hMN.apply, hMN.select,
            hMN.difference]; done)
        | exact WordUnary.eval_congr _ h
        | exact TextOp.eval_congr _ (by simp only [List.map_cons, List.map_nil, h])
        | (rename_i f w; cases f <;>
            simp only [Op.toSmt, WordBinary.toSmt, __smtx_model_eval, h])
        | (rename_i f; cases f <;> simp only [Op.toSmt, SetOp.toSmt, __smtx_model_eval, h])

namespace Parents

/-- Every term has the value of its parent. -/
def Sound (c : Parents) (v : Nat → SmtValue) : Prop := ∀ a b, c[a]? = some b → v a = v b

variable {c : Parents} {v : Nat → SmtValue}

theorem Sound.find (h : c.Sound v) (fuel a : Nat) : v (c.find fuel a) = v a := by
  induction fuel generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Parents.find
    split
    · next b hb => rw [ih, h a b hb]
    · rfl

theorem Sound.same (h : c.Sound v) {a b : Nat} (hab : c.same a b = true) : v a = v b := by
  simp only [Parents.same, Bool.or_eq_true, beq_iff_eq] at hab
  rcases hab with rfl | hab
  · rfl
  · rw [← h.find c.size a, hab, h.find]

theorem Sound.merge (h : c.Sound v) {a b : Nat} (hab : v a = v b) : (c.merge a b).Sound v := by
  unfold Parents.merge
  dsimp only
  split
  · exact h
  · intro x y hxy
    rw [Std.HashMap.getElem?_insert] at hxy
    split at hxy
    · next hx =>
      simp only [beq_iff_eq, Option.some.injEq] at hx hxy
      rw [← hx, ← hxy, h.find, h.find, hab]
    · exact h x y hxy

end Parents

variable {p : Problem} (hp : p.wellFormed = true) {M : SmtModel} (hM : model_wf M)
include hp hM

omit hM in
theorem den_node {i : Nat} (hi : i < p.nodes.size) :
    p.den M i = __smtx_model_eval M (p.nodes[i].op.toSmt (p.nodes[i].args.map p.term)) := by
  unfold Problem.den
  rw [Problem.term_node hi fun x hx => ?_]
  obtain ⟨s, hs⟩ := Problem.exists_sortOf hp hi
  obtain ⟨_, _, _, hargs⟩ := Problem.sortOf_node hs
  obtain ⟨_, _, h⟩ := Problem.exists_of_mem hargs x hx
  exact h.1

omit hM in
/-- The same operator applied to equal arguments has equal values. -/
theorem den_congr {N : SmtModel} (hMN : Similar M N) {a b : Nat} (ha : a < p.nodes.size)
    (hb : b < p.nodes.size) (hop : p.nodes[a].op = p.nodes[b].op)
    (hbinds : p.nodes[a].op.binds = none) (hvar : M = N ∨ ∀ l s, p.nodes[a].op ≠ .var l s)
    (h : p.nodes[a].args.map (p.den M) = p.nodes[b].args.map (p.den N)) :
    p.den M a = p.den N b := by
  rw [den_node hp ha, den_node hp hb, ← hop]
  refine Op.eval_congr hMN hbinds hvar ?_
  rw [List.map_map, List.map_map]
  exact h

variable {get : Nat → Dom} (hv : ∀ i, p.den M i ∈ get i)
include hv

/-- An equation that is true in the cell. -/
theorem den_eq_of_equation {e a b : Nat} (he : p.nodes[e]? = some ⟨.eq, [a, b]⟩)
    (h : (get e).itv.isTrue = true) : p.den M a = p.den M b := by
  obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.1 he
  have hspec := p.spec hp hM hi
  rw [he] at hspec
  obtain ⟨u, w, c, hargs, hr, hb⟩ := spec_eq hspec
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
  rw [hargs.1, hargs.2]
  have := Itv.one_le_of_isTrue (Dom.mem_itv (by rw [hr]; rfl) (hv e)) h
  exact hb.1 (by cases c <;> simp_all)

omit hv in
/-- What the operator of a node says. -/
theorem spec_node {i : Nat} {n : Node} (h : p.nodes[i]? = some n) :
    n.op.Spec (n.args.map (p.den M)) (p.den M i) := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 h
  exact p.spec hp hM hi

theorem Link.pair_sound {c : Parents} (hc : c.Sound (p.den M)) {l : Link} {a b : Nat}
    (h : l.pair p p.sorts get c = some (a, b)) : p.den M a = p.den M b := by
  cases l with
  | equation e =>
    simp only [Link.pair] at h
    split at h
    · next he =>
      split at h
      · next ht => cases h; exact den_eq_of_equation hp hM hv he ht
      · simp at h
    · simp at h
  | branch i =>
    simp only [Link.pair] at h
    split at h
    · next t x y hn =>
      obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
      have hspec := p.spec hp hM hi
      rw [hn] at hspec
      simp only [List.map_cons, List.map_nil] at hspec
      generalize hr : p.den M i = r at hspec
      generalize ht : p.den M t = u at hspec
      cases hspec with
      | @ite d _ _ _ =>
        have hmem := Dom.mem_itv (by rw [ht]; rfl) (hv t)
        split at h
        · next h' =>
          have := Itv.one_le_of_isTrue hmem h'
          cases h
          cases d <;> simp_all
        · split at h
          · next h' =>
            have := Itv.le_zero_of_isFalse hmem h'
            cases h
            cases d <;> simp_all
          · simp at h
    · simp at h
  | value x y =>
    simp only [Link.pair] at h
    split at h
    · next hxy =>
      obtain ⟨h1, h3, h4⟩ := hxy
      cases h
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h3
      refine Dom.eq_of_samePoint h1 (hv _) (hv _) ?_
      rw [p.typeof_den hM (i := a) hs, p.typeof_den hM (i := b) (h4 ▸ hs)]
    · simp at h
  | congruence x y =>
    simp only [Link.pair] at h
    split at h
    · next m n hm hn =>
      split at h
      · next hall =>
        obtain ⟨hop, hbinds, hlen, hargs⟩ := hall
        cases h
        obtain ⟨ha, rfl⟩ := Array.getElem?_eq_some_iff.1 hm
        obtain ⟨hb, rfl⟩ := Array.getElem?_eq_some_iff.1 hn
        refine den_congr hp (.refl M) ha hb hop hbinds (.inl rfl) ?_
        generalize p.nodes[a].args = as at hlen hargs
        generalize p.nodes[b].args = bs at hlen hargs
        induction as generalizing bs with
        | nil => cases bs <;> simp_all
        | cons x as ih =>
          cases bs with
          | nil => simp at hlen
          | cons y bs =>
            simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, List.length_cons,
              Nat.add_right_cancel_iff] at hlen hargs
            rw [List.map_cons, List.map_cons, hc.same hargs.1, ih bs hlen hargs.2]
      · simp at h
    · simp at h
  | swapped x y =>
    simp only [Link.pair] at h
    split at h
    · next x y z w hm hn =>
      split at h
      · next hall =>
        cases h
        obtain ⟨m, n, hmn, ha⟩ := spec_mul (spec_node hp hM hm)
        obtain ⟨m', n', hmn', hb⟩ := spec_mul (spec_node hp hM hn)
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmn hmn'
        have h1 := hmn.1.symm.trans ((hc.same hall.1).trans hmn'.2)
        have h2 := hmn.2.symm.trans ((hc.same hall.2).trans hmn'.1)
        rw [ha, hb, SmtValue.Numeral.inj h1, SmtValue.Numeral.inj h2, mul_comm]
      · simp at h
    · next x y z w hm hn =>
      split at h
      · next hall =>
        cases h
        obtain ⟨m, n, c, hmn, ha, hc'⟩ := spec_eq (spec_node hp hM hm)
        obtain ⟨m', n', c', hmn', hb, hc''⟩ := spec_eq (spec_node hp hM hn)
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmn hmn'
        have h1 := hmn.1.symm.trans ((hc.same hall.1).trans hmn'.2)
        have h2 := hmn.2.symm.trans ((hc.same hall.2).trans hmn'.1)
        rw [ha, hb, SmtValue.Boolean.injEq, Bool.eq_iff_iff, hc', hc'', h1, h2, eq_comm]
      · simp at h
    · simp at h
  | field i k =>
    simp only [Link.pair] at h
    split at h
    · next d n j x e m args hi hk =>
      split at h
      · next hall =>
        obtain ⟨rfl, rfl, hxk⟩ := hall
        obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        have hi := spec_node hp hM hi
        have hk := spec_node hp hM hk
        simp only [List.map_cons, List.map_nil] at hi
        rw [hc.same hxk] at hi
        obtain ⟨u, w, hu, hw, hbuilt⟩ := spec_select hi
        have := hbuilt _ ((List.cons.inj hu).1 ▸ (spec_construct hk).1)
        rw [List.getElem?_map, hy] at this
        rw [hw]
        exact (Option.some.inj this).symm
      · simp at h
    · simp at h
  | argument x y j =>
    simp only [Link.pair] at h
    split at h
    · next d n xs e m ys hx hy =>
      split at h
      · next hall =>
        obtain ⟨rfl, rfl, hxy⟩ := hall
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨a', ha, b', hb, rfl, rfl⟩ := h
        have hx := (spec_construct (spec_node hp hM hx)).1
        have hy := (spec_construct (spec_node hp hM hy)).1
        have := congrArg (·[j]?) (d.built_inj (hx.symm.trans ((hc.same hxy).trans hy))).2
        simpa [ha, hb] using this
      · simp at h
    · simp at h

theorem links_sound (ls : List Link) : (links p p.sorts get ls).Sound (p.den M) := by
  unfold links
  have key : ∀ c : Parents, c.Sound (p.den M) → (ls.foldl (init := c) fun c l =>
      match l.pair p p.sorts get c with
      | some (a, b) => c.merge a b
      | none => c).Sound (p.den M) := by
    induction ls with
    | nil => exact fun _ h => h
    | cons l ls ih =>
      intro c hc
      refine ih _ ?_
      dsimp only
      split
      · next h => exact hc.merge (Link.pair_sound hp hM hv hc h)
      · exact hc
  exact key {} fun a b h => by simp at h

omit hv in
/-- If each term is built from the next one, then the last contains a value that is smaller than
that of the first one. -/
theorem Parents.descends_sound {c : Parents} (hc : c.Sound (p.den M)) {first : Nat} :
    ∀ {ts : List (Nat × Nat)} {k j : Nat}, c.descends p first ((k, j) :: ts) = true →
      sizeOf (p.den M first) < sizeOf (p.den M k)
  | ts, k, j, h => by
    rw [Parents.descends] at h
    split at h
    · next d n args hk =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true] at h
      obtain ⟨⟨a, ha, hsame⟩, hrest⟩ := h
      obtain ⟨hbuilt, -⟩ := spec_construct (spec_node hp hM hk)
      have hlt : sizeOf (p.den M a) < sizeOf (p.den M k) := by
        rw [hbuilt]
        exact d.sizeOf_lt_built (List.mem_map.2 ⟨a, List.mem_of_getElem? ha, rfl⟩)
      rw [hc.same hsame] at hlt
      cases ts with
      | nil => exact hlt
      | cons t ts =>
        obtain ⟨l, i⟩ := t
        simp only [List.isEmpty_cons, Bool.false_eq_true, false_or] at hrest
        exact (Parents.descends_sound hc hrest).trans hlt
    · simp at h

theorem Goal.implied_sound (ls : List Link) (g : Goal) :
    ∀ z ∈ g.implied p get (links p p.sorts get ls), p.den M z.1 ∈ z.2 := by
  have hc := links_sound hp hM hv ls
  cases g with
  | same a b =>
    simp only [Goal.implied]
    split
    · next h =>
      have := hc.same h
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨this ▸ hv b, this ▸ hv a⟩
    · simp
  | equation e =>
    simp only [Goal.implied]
    split
    · next a b he =>
      split
      · next h =>
        have := hc.same h
        obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.1 he
        have hspec := p.spec hp hM hi
        rw [he] at hspec
        obtain ⟨u, w, c, hargs, hr, hb⟩ := spec_eq hspec
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, hr, Dom.mem_bool]
        exact hb.2 (by rw [← hargs.1, ← hargs.2, this])
      · simp
    · simp

  | clash d i j =>
    simp only [Goal.implied]
    split
    · next args hd =>
      split
      · next x y hx hy =>
        split
        · next h =>
          obtain ⟨b, hb, hfalse⟩ := spec_distinct (spec_node hp hM hd)
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, hb, Dom.mem_bool]
          exact hfalse i j _ _ (by rw [List.getElem?_map, hx]; rfl)
            (by rw [List.getElem?_map, hy]; rfl) h.1 (hc.same h.2)
        · simp
      · simp
    · simp
  | apart e d i j =>
    simp only [Goal.implied]
    split
    · next a b args he hd =>
      split
      · next x y hx hy =>
        split
        · next h =>
          obtain ⟨hij, ht, hax, hby⟩ := h
          obtain ⟨b', hb', hfalse⟩ := spec_distinct (spec_node hp hM hd)
          obtain ⟨u, w, c, hargs, hr, hiff⟩ := spec_eq (spec_node hp hM he)
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, hr, Dom.mem_bool]
          have hone := Itv.one_le_of_isTrue (Dom.mem_itv (by rw [hb']; rfl) (hv d)) ht
          rw [← Bool.not_eq_true, hiff, ← hargs.1, ← hargs.2, hc.same hax, hc.same hby]
          intro hxy
          have := hfalse i j _ _ (by rw [List.getElem?_map, hx]; rfl)
            (by rw [List.getElem?_map, hy]; rfl) hij hxy
          subst this
          simp at hone
        · simp
      · simp
    · simp
  | cycle terms =>
    simp only [Goal.implied]
    split
    · next h =>
      cases terms with
      | nil => simp [Parents.descends] at h
      | cons t ts => exact absurd (Parents.descends_sound hp hM hc h) (lt_irrefl _)
    · simp

end Eremos
