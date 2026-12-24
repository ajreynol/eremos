import Eremos.Products
import EremosProofs.LinearReal
import EremosProofs.Polynomial

/-!
# Products of real numbers are sound

`fractions_sound`: every node has the value of its polynomial, divided by the denominator.
`combineSigns_sound`: a sum of products of inequalities that hold is one that holds.
-/

namespace Eremos

open Smtm

namespace Polynomial

variable (f : Nat → ℝ)

theorem eval_times (k : Int) (x : Polynomial) : (x.times k).eval f = k * x.eval f := by
  unfold times
  split
  · next h => simp [h, eval]
  · induction x with
    | nil => simp [eval]
    | cons t x ih => simp only [List.map_cons, eval, ih]; push_cast; ring

/-- If all terms are integers, then so is the value. -/
theorem eval_of_isInteger {v : Nat → SmtValue} {sorts : Array (Option Srt)}
    (hs : ∀ i, (sorts.getD i none).any Srt.isNumber = true → (num? (v i)).isSome = true)
    {x : Polynomial} (h : x.isInteger sorts = true) :
    x.eval (realOf v) = ((x.eval (numOf v) : Int) : ℝ) := by
  have prod : ∀ m : Monomial, (m.all fun i => (sorts.getD i none).any Srt.isNumber) = true →
      (m.map (realOf v)).prod = (((m.map (numOf v)).prod : Int) : ℝ) := by
    intro m
    induction m with
    | nil => simp
    | cons i m ih =>
      intro h
      rw [List.all_cons, Bool.and_eq_true] at h
      simp only [List.map_cons, List.prod_cons, ih h.2, realOf_num (hs _ h.1)]
      push_cast; ring
  unfold isInteger at h
  induction x with
  | nil => simp [eval]
  | cons t x ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    simp only [eval, ih h.2, prod _ h.1]
    push_cast; ring

end Polynomial

/-! ## Polynomials with a denominator -/

namespace Fraction

variable {f : Nat → ℝ} {r s : ℝ} {x y : Fraction}

/-- The polynomial has the value `r`. -/
def Is (f : Nat → ℝ) (r : ℝ) (x : Fraction) : Prop := 0 < x.den ∧ x.sum.eval f = x.den * r

theorem is_term (i : Nat) : (term i).Is f (f i) := by simp [Is, term, Polynomial.eval_term]

theorem is_const (q : Rat) : (const q).Is f q := by
  refine ⟨q.den_pos, ?_⟩
  have h : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq : (q.den : ℝ) * (q : ℝ) = q.num := by
    nth_rewrite 2 [← Rat.num_div_den q]
    push_cast
    field_simp
  simp only [const]
  rw [hq]
  split
  · next h0 => simp [h0, Polynomial.eval]
  · simp [Polynomial.eval]

theorem is_reduce (h : x.Is f r) : x.reduce.Is f r := by
  unfold reduce
  split
  · exact h
  · dsimp only
    split
    · exact h
    · next hg =>
      split
      · next hdvd =>
        have hg : 0 < x.den.gcd x.sum.divisor := by omega
        generalize x.den.gcd x.sum.divisor = g at hg hdvd
        obtain ⟨hden, hterms⟩ := hdvd
        obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero hden
        have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
        have hsum : x.sum.eval f =
            g * Polynomial.eval f (x.sum.map fun (m, a) => (m, a / (g : Int))) := by
          generalize x.sum = as at hterms
          induction as with
          | nil => simp [Polynomial.eval]
          | cons a as ih =>
            simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hterms
            obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hterms.1
            simp only [List.map_cons, Polynomial.eval, ih hterms.2]
            rw [hb, Int.mul_ediv_cancel_left _ (by omega)]
            push_cast; ring
        obtain ⟨hpos, h⟩ := h
        rw [hsum, hd] at h
        rw [hd] at hpos ⊢
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [Nat.mul_div_cancel_left _ hg]
          exact Nat.pos_of_mul_pos_left hpos
        · dsimp only
          rw [Nat.mul_div_cancel_left _ hg]
          push_cast at h
          refine mul_left_cancel₀ hg' ?_
          linarith
      · exact h

theorem is_add (hx : x.Is f r) (hy : y.Is f s) : (x.add y).Is f (r + s) := by
  unfold add
  split
  · next h => exact ⟨hx.1, by simp only [Polynomial.eval_add, hx.2, hy.2, h]; ring⟩
  · refine is_reduce ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_times, hx.2, hy.2]
    push_cast; ring

theorem is_mul (hx : x.Is f r) (hy : y.Is f s) : (x.mul y).Is f (r * s) := by
  refine is_reduce ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
  simp only [Polynomial.eval_mul, hx.2, hy.2]
  push_cast; ring

theorem is_times (k : Int) (hx : x.Is f r) :
    ({ x with sum := x.sum.times k } : Fraction).Is f (k * r) :=
  ⟨hx.1, by simp only [Polynomial.eval_times, hx.2]; ring⟩

theorem is_orTerm {i : Nat} (hx : x.Is f (f i)) : (x.orTerm i).Is f (f i) := by
  unfold orTerm
  split
  · exact is_term i
  · exact hx

end Fraction

theorem Linear.substitute_is {f : Nat → ℝ} {get : Nat → Fraction} (hget : ∀ i, (get i).Is f (f i))
    (x : Linear) : (x.substitute get).Is f (x.evalReal f) := by
  unfold substitute evalReal
  have h0 := Fraction.is_const (f := f) x.const
  rw [Rat.cast_intCast] at h0
  generalize Fraction.const (x.const : Rat) = sum at h0
  generalize (x.const : ℝ) = r at h0
  induction x.terms generalizing sum r with
  | nil => simpa [evalRealTerms] using h0
  | cons t ts ih =>
    rw [List.foldl_cons, evalRealTerms, ← add_assoc]
    exact ih _ _ (Fraction.is_add h0 (Fraction.is_times t.2 (hget t.1)))

/-! ## Nodes -/

variable {v : Nat → SmtValue} {sorts : Array (Option Srt)}
  (hs : ∀ i, (sorts.getD i none).any Srt.isNumber = true → (num? (v i)).isSome = true)

include hs in
theorem fraction_node_sound {polynomial : Nat → Polynomial} {get : Nat → Fraction}
    (hl : ∀ a, (polynomial a).eval (numOf v) = numOf v a)
    (hget : ∀ a, (get a).Is (realOf v) (realOf v a)) {i : Nat} {n : Node}
    (h : n.op.Spec (n.args.map v) (v i)) :
    (n.fraction sorts polynomial get i).Is (realOf v) (realOf v i) := by
  obtain ⟨op, args⟩ := n
  have integer : ∀ a, realOf v a = realOf v i → (num? (v a)).isSome = true →
      (if (polynomial a).isInteger sorts then { sum := polynomial a } else .term i : Fraction).Is
        (realOf v) (realOf v i) := by
    intro a ha hnum
    split
    · next hint =>
      refine ⟨Nat.one_pos, ?_⟩
      rw [Polynomial.eval_of_isInteger hs hint, hl, ← ha, realOf_num hnum]
      simp
    · exact Fraction.is_term i
  unfold Node.fraction
  dsimp only at h ⊢
  split
  · next q =>
    generalize hi : v i = w at h
    cases h
    rw [realOf_real hi]
    exact Fraction.is_const q
  · next a b =>
    obtain ⟨x, y, hargs, hi⟩ := spec_realAdd h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    refine Fraction.is_orTerm ?_
    rw [realOf_real hi, ← realOf_real hargs.1, ← realOf_real hargs.2]
    exact Fraction.is_add (hget a) (hget b)
  · next a b =>
    obtain ⟨x, y, hargs, hi⟩ := spec_realMul h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    split
    · exact Fraction.is_term i
    · refine Fraction.is_orTerm ?_
      rw [realOf_real hi, ← realOf_real hargs.1, ← realOf_real hargs.2]
      exact Fraction.is_mul (hget a) (hget b)
  · next a =>
    obtain ⟨n, hargs, hi⟩ := spec_toReal h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    refine integer a ?_ (by rw [hargs]; rfl)
    rw [realOf_num (by rw [hargs]; rfl), numOf_numeral hargs, realOf_real hi]
  · next a b =>
    obtain ⟨x, y, _, hi⟩ := spec_add h
    exact integer i rfl (by rw [hi]; rfl)
  · next a b =>
    obtain ⟨x, y, _, hi⟩ := spec_mul h
    exact integer i rfl (by rw [hi]; rfl)
  · exact Fraction.is_term i

section

variable {p : Problem}
  (hp : ∀ i (hi : i < p.nodes.size), p.nodes[i].op.Spec (p.nodes[i].args.map v) (v i))
include hs hp

theorem fractions_sound (i : Nat) :
    ((p.fractions sorts p.polynomials).getD i (.term i)).Is (realOf v) (realOf v i) := by
  have key : ∀ (n : Nat) (hn : n ≤ p.nodes.size) (i : Nat),
      ((Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array Fraction)) fun i h done =>
        done.push ((p.nodes[i]'(by omega)).fraction sorts (fun a => p.polynomials.getD a (.term a))
          (fun a => done.getD a (.term a)) i)).getD i (.term i)).Is (realOf v) (realOf v i) ∧
      (Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array Fraction)) fun i h done =>
        done.push ((p.nodes[i]'(by omega)).fraction sorts (fun a => p.polynomials.getD a (.term a))
          (fun a => done.getD a (.term a)) i)).size = n := by
    intro n
    induction n with
    | zero => intro _ i; simpa using Fraction.is_term i
    | succ n ih =>
      intro hn i
      have hsize := (ih (by omega) i).2
      have hget := fun a => (ih (by omega) a).1
      rw [Nat.fold_succ]
      refine ⟨?_, by rw [Array.size_push, hsize]⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsize]
      split
      · next h =>
        subst h
        exact fraction_node_sound hs (polynomials_sound hp) hget (hp i (by omega))
      · rw [← Array.getD_eq_getD_getElem?]
        exact hget i
  exact (key p.nodes.size (Nat.le_refl _) i).1

end

/-! ## Inequalities -/

/-- The inequality holds. -/
def Sign.Holds (f : Nat → ℝ) (x : Sign) : Prop :=
  0 ≤ x.sum.eval f ∧ (x.strict = true → 0 < x.sum.eval f)

theorem Sign.add_holds {f : Nat → ℝ} {x y : Sign} (hx : x.Holds f) (hy : y.Holds f) (w : Nat) :
    (x.add w y).Holds f := by
  simp only [Holds, add, Polynomial.eval_add, Polynomial.eval_times, Bool.or_eq_true,
    Bool.and_eq_true, bne_iff_ne]
  have hw : (0 : ℝ) ≤ ((w : Int) : ℝ) := by positivity
  have hwy := mul_nonneg hw hy.1
  refine ⟨add_nonneg hx.1 hwy, ?_⟩
  rintro (h | ⟨h, h0⟩)
  · exact add_pos_of_pos_of_nonneg (hx.2 h) hwy
  · have hw : (0 : ℝ) < ((w : Int) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    exact add_pos_of_nonneg_of_pos hx.1 (mul_pos hw (hy.2 h))

theorem Sign.not_holds {f : Nat → ℝ} {x : Sign} (h : x.isFalse = true) : ¬ x.Holds f := by
  unfold isFalse at h
  intro hx
  split at h
  · next hsum =>
    have := hx.2 h
    rw [hsum] at this
    simp [Polynomial.eval] at this
  · next a hsum =>
    have h : (a : ℝ) < 0 := by exact_mod_cast of_decide_eq_true h
    have := hx.1
    rw [hsum] at this
    simp only [Polynomial.eval, List.map_nil, List.prod_nil, mul_one, add_zero] at this
    linarith
  · cases h

include hs

theorem signOf_sound {fraction : Nat → Fraction} {inequality : RealSource → Option Positive}
    (hfraction : ∀ i, (fraction i).Is (realOf v) (realOf v i))
    (hinequality : ∀ {s x}, inequality s = some x → x.Holds (realOf v)) (s : RealSource) :
    ∀ {x : Sign}, signOf sorts fraction inequality s = some x → x.Holds (realOf v) := by
  have linear : ∀ s {x : Sign}, ((inequality s).map fun x =>
      let x := x.round sorts
      ({ sum := (x.sum.substitute fraction).sum, strict := x.strict } : Sign)) = some x →
      x.Holds (realOf v) := by
    intro s x h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    have hy := Positive.round_holds hs (hinequality hy)
    obtain ⟨hpos, hsum⟩ := Linear.substitute_is hfraction (y.round sorts).sum
    have hpos : (0 : ℝ) < ((y.round sorts).sum.substitute fraction).den := by exact_mod_cast hpos
    simp only [Sign.Holds, hsum]
    exact ⟨mul_nonneg hpos.le hy.1, fun h => mul_pos hpos (hy.2 h)⟩
  induction s with
  | times s t ihs iht =>
    intro x h
    simp only [signOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, z, hz, rfl⟩ := h
    have hy := ihs hy
    have hz := iht hz
    simp only [Sign.Holds, Polynomial.eval_mul, Bool.and_eq_true]
    exact ⟨mul_nonneg hy.1 hz.1, fun h => mul_pos (hy.2 h.1) (hz.2 h.2)⟩
  | square x =>
    intro y h
    simp only [signOf, Option.some.injEq] at h
    subst h
    simp only [Sign.Holds, Polynomial.eval_mul]
    exact ⟨mul_self_nonneg _, by simp⟩
  | cancel s t e ihs iht =>
    intro x h
    simp only [signOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, z, hz, h⟩ := h
    split at h
    · next hsum =>
      cases h
      have hy := (ihs hy).1
      have hz := (iht hz).1
      have hsum := congrArg (Polynomial.eval (realOf v)) hsum
      rw [Polynomial.eval_add] at hsum
      simp only [Polynomial.eval] at hsum
      have h0 : y.sum.eval (realOf v) = 0 := by linarith
      simp [Sign.Holds, Polynomial.eval_mul, h0]
    · cases h
  | _ => intro x h; exact linear _ h

/-- A sum of inequalities that is false shows that there is no such model. -/
theorem combineSigns_sound {fraction : Nat → Fraction} {inequality : RealSource → Option Positive}
    (hfraction : ∀ i, (fraction i).Is (realOf v) (realOf v i))
    (hinequality : ∀ {s x}, inequality s = some x → x.Holds (realOf v))
    (weights : List (Nat × RealSource)) :
    (combineSigns sorts fraction inequality weights).Holds (realOf v) := by
  unfold combineSigns
  have h0 : ({} : Sign).Holds (realOf v) := by simp [Sign.Holds, Polynomial.eval]
  generalize ({} : Sign) = sum at h0
  induction weights generalizing sum with
  | nil => exact h0
  | cons w ws ih =>
    obtain ⟨w, s⟩ := w
    rw [List.foldl_cons]
    refine ih _ ?_
    dsimp only
    split
    · next x hx => exact Sign.add_holds h0 (signOf_sound hs hfraction hinequality s hx) w
    · exact h0

end Eremos
