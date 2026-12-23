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

/-- The value of a term without binders depends only on the values of its arguments. -/
theorem Op.eval_congr {M : SmtModel} {op : Op} {ts us : List SmtTerm}
    (h : ts.map (__smtx_model_eval M) = us.map (__smtx_model_eval M)) :
    __smtx_model_eval M (op.toSmt ts) = __smtx_model_eval M (op.toSmt us) := by
  by_cases hop : ∃ f ps s, op = .apply f ps s
  · obtain ⟨f, ps, s, rfl⟩ := hop
    simp only [Op.toSmt]
    have key : ∀ (ts us : List SmtTerm) (f g : SmtTerm),
        ts.map (__smtx_model_eval M) = us.map (__smtx_model_eval M) →
        (∀ s d i j, f ≠ .DtSel s d i j) → (∀ s d i, f ≠ .DtTester s d i) →
        (∀ s d i j, g ≠ .DtSel s d i j) → (∀ s d i, g ≠ .DtTester s d i) →
        __smtx_model_eval M f = __smtx_model_eval M g →
        __smtx_model_eval M (ts.foldl .Apply f) = __smtx_model_eval M (us.foldl .Apply g) := by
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
          rw [eval_apply hf hf', eval_apply hg hg', h.1, hfg]
    exact key ts us _ _ h (by simp) (by simp) (by simp) (by simp) rfl
  · have hlen : ts.length = us.length := by simpa using congrArg List.length h
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ts⟩⟩⟩⟩ := ts <;>
      obtain _ | ⟨a', _ | ⟨b', _ | ⟨c', _ | ⟨d', us⟩⟩⟩⟩ := us <;>
      simp only [List.length_cons, List.length_nil] at hlen <;> try omega
    all_goals
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      cases op <;> first
        | rfl
        | exact absurd ⟨_, _, _, rfl⟩ hop
        | (simp only [Op.toSmt, __smtx_model_eval, h]; done)
        | (rename_i f w; cases f <;>
            simp only [Op.toSmt, WordUnary.toSmt, WordBinary.toSmt, __smtx_model_eval, h])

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
/-- The same operator applied to equal arguments has equal values. -/
theorem den_congr {a b : Nat} (ha : a < p.nodes.size) (hb : b < p.nodes.size)
    (hop : p.nodes[a].op = p.nodes[b].op)
    (h : p.nodes[a].args.map (p.den M) = p.nodes[b].args.map (p.den M)) : p.den M a = p.den M b := by
  have hterm : ∀ i (hi : i < p.nodes.size),
      p.term i = p.nodes[i].op.toSmt (p.nodes[i].args.map p.term) := by
    intro i hi
    refine Problem.term_node hi fun x hx => ?_
    obtain ⟨s, hs⟩ := Problem.exists_sortOf hp hi
    obtain ⟨_, _, _, hargs⟩ := Problem.sortOf_node hs
    obtain ⟨_, _, h⟩ := Problem.exists_of_mem hargs x hx
    exact h.1
  unfold Problem.den
  rw [hterm a ha, hterm b hb, hop]
  refine Op.eval_congr ?_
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
      obtain ⟨h1, h2, h3, h4⟩ := hxy
      cases h
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h1
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h3
      refine eq_of_num? (Dom.num?_of_point? (hv _) hn) (Dom.num?_of_point? (hv _) (h2 ▸ hn)) ?_
      rw [p.typeof_den hM (i := a) hs, p.typeof_den hM (i := b) (h4 ▸ hs)]
    · simp at h
  | congruence x y =>
    simp only [Link.pair] at h
    split at h
    · next m n hm hn =>
      split at h
      · next hall =>
        obtain ⟨hop, hlen, hargs⟩ := hall
        cases h
        obtain ⟨ha, rfl⟩ := Array.getElem?_eq_some_iff.1 hm
        obtain ⟨hb, rfl⟩ := Array.getElem?_eq_some_iff.1 hn
        refine den_congr hp ha hb hop ?_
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

end Eremos
