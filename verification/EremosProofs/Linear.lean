import Eremos.Linear
import EremosProofs.Rules

/-!
# Linear arithmetic is sound

`numOf v i` is the number that the value of term `i` stands for, or `0` if it stands
for none. Every node equals its linear expression (`linears_sound`), every inequality
taken from the domains holds (`inequality_sound`), and so does every sum of them.
-/

namespace Eremos

open Smtm

def numOf (v : Nat → SmtValue) (i : Nat) : Int := (num? (v i)).getD 0

namespace Linear

/-- The value of an expression. -/
def evalTerms (f : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (i, a) :: as => a * f i + evalTerms f as

def eval (f : Nat → Int) (x : Linear) : Int := x.const + evalTerms f x.terms

variable (f : Nat → Int)

@[simp] theorem eval_term (i : Nat) : (term i).eval f = f i := by simp [term, eval, evalTerms]

theorem evalTerms_merge (as bs : List (Nat × Int)) :
    evalTerms f (merge as bs) = evalTerms f as + evalTerms f bs := by
  fun_induction merge as bs with
  | case1 => simp [evalTerms]
  | case2 => simp [evalTerms]
  | case3 i a as j b bs h ih => simp only [evalTerms] at ih ⊢; rw [ih]; ring
  | case4 i a as j b bs h h' ih => simp only [evalTerms] at ih ⊢; rw [ih]; ring
  | case5 i a as j b bs h h' h0 ih =>
    obtain rfl : i = j := by omega
    simp only [evalTerms]
    rw [ih, show b = -a by omega]; ring
  | case6 i a as j b bs h h' h0 ih =>
    obtain rfl : i = j := by omega
    simp only [evalTerms]
    rw [ih]; ring

@[simp] theorem eval_add (x y : Linear) : (x.add y).eval f = x.eval f + y.eval f := by
  simp only [add, eval, evalTerms_merge]; ring

@[simp] theorem eval_scale (k : Int) (x : Linear) : (x.scale k).eval f = k * x.eval f := by
  unfold scale
  split
  · next h => simp [h, eval, evalTerms]
  · have : ∀ as : List (Nat × Int),
        evalTerms f (as.map fun (i, a) => (i, k * a)) = k * evalTerms f as := by
      intro as
      induction as with
      | nil => simp [evalTerms]
      | cons a as ih => simp only [List.map_cons, evalTerms, ih]; ring
    simp only [eval, this]; ring

@[simp] theorem eval_sub (x y : Linear) : (x.sub y).eval f = x.eval f - y.eval f := by
  simp only [sub, eval_add, eval_scale]; ring

@[simp] theorem eval_const (k : Int) : ({ const := k } : Linear).eval f = k := by
  simp [eval, evalTerms]

theorem tighten_nonneg {x : Linear} (h : 0 ≤ x.eval f) : 0 ≤ x.tighten.eval f := by
  unfold tighten
  dsimp only
  split
  · exact h
  · next hg =>
    split
    · next hdvd =>
      have hg : (0 : Int) < x.divisor := by omega
      generalize (x.divisor : Int) = g at hg hdvd
      have hterms : evalTerms f x.terms =
          g * evalTerms f (x.terms.map fun (i, a) => (i, a / g)) := by
        generalize x.terms = as at hdvd
        induction as with
        | nil => simp [evalTerms]
        | cons a as ih =>
          simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hdvd
          simp only [List.map_cons, evalTerms, ih hdvd.2]
          have : a.2 = g * (a.2 / g) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdvd.1)).symm
          calc a.2 * f a.1 + _ = g * (a.2 / g) * f a.1 + _ := by rw [← this]
            _ = _ := by ring
      simp only [eval] at h ⊢
      rw [hterms] at h
      have : -evalTerms f (x.terms.map fun (i, a) => (i, a / g)) ≤ x.const / g := by
        rw [Int.le_ediv_iff_mul_le hg]
        linarith [mul_comm (evalTerms f (x.terms.map fun (i, a) => (i, a / g))) g]
      linarith
    · exact h

end Linear

/-! ## Nodes -/

variable {v : Nat → SmtValue}

theorem numOf_eq {i : Nat} {n : Int} (h : num? (v i) = some n) : numOf v i = n := by
  simp [numOf, h]

theorem numOf_numeral {i : Nat} {n : Int} (h : v i = .Numeral n) : numOf v i = n := by
  simp [numOf, h]

theorem spec_int {k : Int} {us : List SmtValue} {w : SmtValue} (h : Op.Spec (.int k) us w) :
    w = .Numeral k := by cases h; rfl

theorem spec_add {us : List SmtValue} {w : SmtValue} (h : Op.Spec .add us w) :
    ∃ x y : Int, us = [.Numeral x, .Numeral y] ∧ w = .Numeral (x + y) := by cases h; exact ⟨_, _, rfl, rfl⟩

theorem spec_mul {us : List SmtValue} {w : SmtValue} (h : Op.Spec .mul us w) :
    ∃ x y : Int, us = [.Numeral x, .Numeral y] ∧ w = .Numeral (x * y) := by cases h; exact ⟨_, _, rfl, rfl⟩

theorem spec_le {us : List SmtValue} {w : SmtValue} (h : Op.Spec .le us w) :
    ∃ x y : Int, us = [.Numeral x, .Numeral y] ∧ w = .Boolean (decide (x ≤ y)) := by
  cases h; exact ⟨_, _, rfl, rfl⟩

theorem spec_eq {us : List SmtValue} {w : SmtValue} (h : Op.Spec .eq us w) :
    ∃ x y b, us = [x, y] ∧ w = .Boolean b ∧ (b = true ↔ x = y) := by
  cases h with | eq _ hb => exact ⟨_, _, _, rfl, rfl, hb⟩

theorem spec_ite {us : List SmtValue} {w : SmtValue} (h : Op.Spec .ite us w) :
    ∃ (c : Bool) (x y : _), us = [.Boolean c, x, y] ∧ w = if c then x else y := by
  cases h; exact ⟨_, _, _, rfl, rfl⟩

theorem spec_div {k : Int} {us : List SmtValue} {w : SmtValue} (h : Op.Spec (.div k) us w) :
    ∃ x : Int, k ≠ 0 ∧ us = [.Numeral x] ∧ w = .Numeral (x / k) := by
  cases h with | div hk => exact ⟨_, hk, rfl, rfl⟩

theorem spec_mod {k : Int} {us : List SmtValue} {w : SmtValue} (h : Op.Spec (.mod k) us w) :
    ∃ x : Int, k ≠ 0 ∧ us = [.Numeral x] ∧ w = .Numeral (x % k) := by
  cases h with | mod hk => exact ⟨_, hk, rfl, rfl⟩

theorem linear_node_sound {get : Nat → Linear} (hget : ∀ a, (get a).eval (numOf v) = numOf v a)
    {i : Nat} {n : Node} (h : n.op.Spec (n.args.map v) (v i)) :
    (n.linear get i).eval (numOf v) = numOf v i := by
  obtain ⟨op, args⟩ := n
  unfold Node.linear
  dsimp only at h ⊢
  split
  · simp [numOf_numeral (spec_int h)]
  · obtain ⟨x, y, hargs, hi⟩ := spec_add h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    split
    · simp
    · simp [hget, numOf_numeral hargs.1, numOf_numeral hargs.2, numOf_numeral hi]
  · next a b =>
    obtain ⟨x, y, hargs, hi⟩ := spec_mul h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    have ha := (hget a).trans (numOf_numeral hargs.1)
    have hb := (hget b).trans (numOf_numeral hargs.2)
    split
    · next hx =>
      have : (get a).const = x := by
        rw [← ha]; simp [Linear.eval, List.isEmpty_iff.1 hx, Linear.evalTerms]
      simp [this, hb, numOf_numeral hi]
    · split
      · next hy =>
        have : (get b).const = y := by
          rw [← hb]; simp [Linear.eval, List.isEmpty_iff.1 hy, Linear.evalTerms]
        simp [this, ha, numOf_numeral hi, mul_comm]
      · simp
  · simp

section

variable {p : Problem}
  (hp : ∀ i (hi : i < p.nodes.size), p.nodes[i].op.Spec (p.nodes[i].args.map v) (v i))
include hp

theorem linears_sound (i : Nat) :
    (p.linears.getD i (.term i)).eval (numOf v) = numOf v i := by
  have key : ∀ (n : Nat) (hn : n ≤ p.nodes.size) (i : Nat),
      ((Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array Linear)) fun i h done =>
        done.push ((p.nodes[i]'(by omega)).linear (fun a => done.getD a (.term a)) i)).getD i
          (.term i)).eval (numOf v) = numOf v i ∧
      (Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array Linear)) fun i h done =>
        done.push ((p.nodes[i]'(by omega)).linear (fun a => done.getD a (.term a)) i)).size = n := by
    intro n
    induction n with
    | zero => intro _ i; simp
    | succ n ih =>
      intro hn i
      have hsize := (ih (by omega) i).2
      have hget := fun a => (ih (by omega) a).1
      rw [Nat.fold_succ]
      refine ⟨?_, by rw [Array.size_push, hsize]⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
      split
      · next hi =>
        rw [hsize] at hi
        subst hi
        exact linear_node_sound hget (hp i (by omega))
      · rw [← Array.getD_eq_getD_getElem?]; exact hget i
  exact (key p.nodes.size le_rfl i).1

omit hp in
theorem compare_sound {f : Nat → Int} {upper : Bool} {x y : Linear} (h : x.eval f = y.eval f) :
    0 ≤ (Linear.compare upper x y).eval f := by
  unfold Linear.compare
  split <;> rw [Linear.eval_sub, h] <;> omega

omit hp in
theorem numOf_mem {get : Nat → Dom} (hv : ∀ i, v i ∈ get i) {i : Nat}
    (h : (get i).itv ≠ .top) : numOf v i ∈ (get i).itv := by
  have hvi := hv i
  cases hd : get i with
  | any => simp [hd, Dom.itv] at h
  | num I =>
    rw [hd] at hvi
    obtain ⟨n, hn, hI, _⟩ := Dom.mem_num.1 hvi
    exact numOf_eq hn ▸ hI

theorem inequality_sound {get : Nat → Dom} (hv : ∀ i, v i ∈ get i) {s : Source}
    {x : Linear} (h : inequality p p.linears get s = some x) : 0 ≤ x.eval (numOf v) := by
  have hl := linears_sound hp
  -- What the domain of a Boolean says about its value.
  have hbool : ∀ {i : Nat} {b : Bool}, v i = .Boolean b →
      ((get i).itv.isTrue = true → b = true) ∧ ((get i).itv.isFalse = true → b = false) := by
    intro i b hi
    have hmem := Dom.mem_itv (num?_boolean _) (hi ▸ hv i)
    constructor <;> intro h
    · have := Itv.one_le_of_isTrue hmem h
      cases b <;> simp_all
    · have := Itv.le_zero_of_isFalse hmem h
      cases b <;> simp_all
  unfold inequality at h
  dsimp only at h
  split at h
  · split at h
    · next a b hn =>
      obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
      have hspec := hp _ hi
      rw [hn] at hspec
      obtain ⟨x, y, hargs, hr⟩ := spec_le hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      split at h
      · next ht =>
        have hxy : x ≤ y := of_decide_eq_true ((hbool hr).1 ht)
        cases h
        simp only [Linear.eval_sub, hl, numOf_numeral hargs.1, numOf_numeral hargs.2]; omega
      · split at h
        · next hf =>
          have hxy : ¬ x ≤ y := of_decide_eq_false ((hbool hr).2 hf)
          cases h
          simp only [Linear.eval_sub, Linear.eval_add, Linear.eval_const, hl,
            numOf_numeral hargs.1, numOf_numeral hargs.2]
          omega
        · cases h
    · next a b hn =>
      obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
      have hspec := hp _ hi
      rw [hn] at hspec
      obtain ⟨u, w, c, hargs, hr, hc⟩ := spec_eq hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      split at h
      · next ht =>
        have hab : v a = v b := by rw [hargs.1, hargs.2, hc.1 ((hbool hr).1 ht)]
        cases h
        exact compare_sound (by rw [hl, hl, numOf, hab, numOf])
      · cases h
    · next c a b hn =>
      obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
      have hspec := hp _ hi
      rw [hn] at hspec
      obtain ⟨t, u, w, hargs, hr⟩ := spec_ite hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      split at h
      · next ht =>
        rw [(hbool hargs.1).1 ht, ite_eq_left rfl, ← hargs.2.1] at hr
        cases h
        exact compare_sound (by rw [hl, hl, numOf, hr, numOf])
      · split at h
        · next hf =>
          rw [(hbool hargs.1).2 hf, ite_eq_right Bool.false_ne_true, ← hargs.2.2] at hr
          cases h
          exact compare_sound (by rw [hl, hl, numOf, hr, numOf])
        · cases h
    · next k a hn =>
      obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
      have hspec := hp _ hi
      rw [hn] at hspec
      obtain ⟨x, hk, hargs, hr⟩ := spec_div hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      have h1 := Int.emod_nonneg x hk
      have h2 := Int.emod_lt_abs x hk
      have h3 := Int.emod_add_mul_ediv x k
      rw [Int.abs_eq_natAbs] at h2
      cases h
      split <;> simp only [Linear.eval_sub, Linear.eval_scale, Linear.eval_const, hl,
        numOf_numeral hargs, numOf_numeral hr] <;> omega
    · cases h
  · split at h
    · next hhi =>
      have := (numOf_mem hv (i := s.node) (by rintro h; simp [h, Itv.top] at hhi)).2 _ hhi
      cases h; simp only [Linear.eval_sub, Linear.eval_const, hl]; omega
    · next hlo =>
      have := (numOf_mem hv (i := s.node) (by rintro h; simp [h, Itv.top] at hlo)).1 _ hlo
      cases h; simp only [Linear.eval_sub, Linear.eval_const, hl]; omega
    · cases h

theorem combine_sound {get : Nat → Dom} (hv : ∀ i, v i ∈ get i)
    (weights : List (Nat × Source)) :
    0 ≤ (combine p p.linears get weights).eval (numOf v) := by
  unfold combine
  have h0 : 0 ≤ ({} : Linear).eval (numOf v) := by simp [Linear.eval, Linear.evalTerms]
  generalize ({} : Linear) = sum at h0
  induction weights generalizing sum with
  | nil => exact h0
  | cons w ws ih =>
    obtain ⟨w, s⟩ := w
    rw [List.foldl_cons]
    refine ih _ ?_
    dsimp only
    split
    · next x hx =>
      have := Linear.tighten_nonneg _ (inequality_sound hp hv hx)
      simp only [Linear.eval_add, Linear.eval_scale]
      positivity
    · exact h0

end

theorem linear_implied_sound {get : Nat → Dom} (hv : ∀ i, v i ∈ get i) {x : Linear}
    (h : 0 ≤ x.eval (numOf v)) : ∀ z ∈ x.implied get, v z.1 ∈ z.2 := by
  unfold Linear.implied
  split
  · next ht =>
    split
    · next hc => simp [Linear.eval, ht, Linear.evalTerms] at h; omega
    · simp
  · next i a ht =>
    split
    · next I hd =>
      have hvi := hv i
      rw [hd] at hvi
      obtain ⟨n, hn, _⟩ := Dom.mem_num.1 hvi
      simp only [Linear.eval, ht, Linear.evalTerms, numOf_eq hn, add_zero] at h
      split
      · next ha =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        refine Dom.mem_num_of hn (Itv.mem_atLeast.2 ?_)
        have : -n ≤ x.const / a := (Int.le_ediv_iff_mul_le ha).2 (by linarith [mul_comm a n])
        omega
      · split
        · next ha =>
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
          refine Dom.mem_num_of hn (Itv.mem_atMost.2 ?_)
          exact (Int.le_ediv_iff_mul_le (by omega)).2 (by linarith [mul_comm a n])
        · simp
    · simp
  · simp

/-- What a weighted sum of inequalities implies about domains is true. -/
theorem combine_implied_sound {p : Problem}
    (hp : ∀ i (hi : i < p.nodes.size), p.nodes[i].op.Spec (p.nodes[i].args.map v) (v i))
    {get : Nat → Dom} (hv : ∀ i, v i ∈ get i) (weights : List (Nat × Source)) :
    ∀ z ∈ (combine p p.linears get weights).tighten.implied get, v z.1 ∈ z.2 :=
  linear_implied_sound hv (Linear.tighten_nonneg _ (combine_sound hp hv weights))

end Eremos
