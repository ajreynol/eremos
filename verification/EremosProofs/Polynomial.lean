import Eremos.Polynomial
import EremosProofs.Linear

/-!
# Polynomials have the value of the term they stand for

`polynomials_sound`: in every model, each integer term equals its polynomial.
-/

namespace Eremos

namespace Polynomial

variable {R : Type} [CommRing R]

/-- The value of a polynomial, given that of the terms. -/
def eval (f : Nat → R) : Polynomial → R
  | [] => 0
  | (m, a) :: x => a * (m.map f).prod + eval f x

variable (f : Nat → R)

theorem eval_term (i : Nat) : eval f (term i) = f i := by simp [term, eval]

theorem eval_add (x y : Polynomial) : eval f (add x y) = eval f x + eval f y := by
  fun_induction add x y with
  | case1 => simp [eval]
  | case2 => simp [eval]
  | case3 a xs m b ys h ih =>
    have : b = -a := by omega
    subst this
    simp only [eval, ih]; push_cast; ring
  | case4 a xs m b ys h ih => simp only [eval, ih]; push_cast; ring
  | case5 m a xs n b ys _ _ ih => simp only [eval] at ih ⊢; rw [ih]; ring
  | case6 m a xs n b ys _ _ ih => simp only [eval] at ih ⊢; rw [ih]; ring

theorem eval_scale (m : Monomial) (a : Int) (x : Polynomial) :
    eval f (scale m a x) = a * (m.map f).prod * eval f x := by
  unfold scale
  induction x with
  | nil => simp [eval]
  | cons t x ih =>
    rw [List.map_cons, List.foldr_cons, eval_add, ih]
    simp only [eval]
    rw [((List.mergeSort_perm (m ++ t.1) _).map f).prod_eq, List.map_append, List.prod_append]
    push_cast; ring

theorem eval_mul (x y : Polynomial) : eval f (mul x y) = eval f x * eval f y := by
  unfold mul
  induction x with
  | nil => simp [eval]
  | cons t x ih =>
    rw [List.foldr_cons, eval_add, eval_scale, ih]
    simp only [eval]
    ring

theorem eval_constant (k : Int) : eval f (constant k) = k := by
  unfold constant
  split <;> simp_all [eval]

/-- If every coefficient is a multiple of `2 ^ w`, then so is the value. -/
theorem eval_of_isZero {f : Nat → Int} {w : Nat} : ∀ {x : Polynomial}, x.isZero w = true →
    eval f x ≡ 0 [ZMOD (2 ^ w : Nat)]
  | [], _ => rfl
  | (m, a) :: x, h => by
    rw [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have ha : a ≡ 0 [ZMOD (2 ^ w : Nat)] := h.1
    simpa [eval] using (ha.mul_right (m.map f).prod).add (eval_of_isZero (f := f) (x := x) h.2)

end Polynomial

variable {v : Nat → Smtm.SmtValue}

theorem polynomial_node_sound {get : Nat → Polynomial}
    (hget : ∀ a, (get a).eval (numOf v) = numOf v a) {i : Nat} {n : Node}
    (h : n.op.Spec (n.args.map v) (v i)) : (n.polynomial get i).eval (numOf v) = numOf v i := by
  obtain ⟨op, args⟩ := n
  have small : ∀ x : Polynomial, x.eval (numOf v) = numOf v i →
      (if x.length > Polynomial.maxTerms then .term i else x).eval (numOf v) = numOf v i := by
    intro x hx
    split
    · exact Polynomial.eval_term _ i
    · exact hx
  unfold Node.polynomial
  dsimp only at h ⊢
  split
  · rw [numOf_numeral (spec_int h)]
    split <;> simp_all [Polynomial.eval]
  · obtain ⟨x, y, hargs, hi⟩ := spec_add h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    refine small _ ?_
    rw [Polynomial.eval_add, hget, hget, numOf_numeral hargs.1, numOf_numeral hargs.2,
      numOf_numeral hi]
  · obtain ⟨x, y, hargs, hi⟩ := spec_mul h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    split
    · exact Polynomial.eval_term _ i
    · refine small _ ?_
      rw [Polynomial.eval_mul, hget, hget, numOf_numeral hargs.1, numOf_numeral hargs.2,
        numOf_numeral hi]
  · exact Polynomial.eval_term _ i

/-- If the term is a bit-vector of width `w`, then the polynomial equals it modulo `2 ^ w`. -/
def IsPolynomial (v : Nat → Smtm.SmtValue) (i : Nat) (x : Polynomial) : Prop :=
  ∀ w n : Nat, v i = wordValue w n → n < 2 ^ w → x.eval (numOf v) ≡ n [ZMOD (2 ^ w : Nat)]

theorem isPolynomial_of {i w n : Nat} {x : Polynomial} (hi : v i = wordValue w n)
    (h : x.eval (numOf v) ≡ n [ZMOD (2 ^ w : Nat)]) : IsPolynomial v i x := by
  intro w' n' hi' _
  obtain ⟨rfl, rfl⟩ := wordValue_inj (hi.symm.trans hi')
  exact h

theorem isPolynomial_term (i : Nat) : IsPolynomial v i (.term i) := by
  intro w n hi hn
  rw [Polynomial.eval_term, numOf_word hi hn]

theorem polynomials_sound {p : Problem}
    (hp : ∀ i (hi : i < p.nodes.size), p.nodes[i].op.Spec (p.nodes[i].args.map v) (v i))
    (i : Nat) : (p.polynomials.getD i (.term i)).eval (numOf v) = numOf v i := by
  have key : ∀ (n : Nat) (hn : n ≤ p.nodes.size) (i : Nat),
      ((Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array Polynomial)) fun i h done =>
        done.push ((p.nodes[i]'(by omega)).polynomial (fun a => done.getD a (.term a)) i)).getD i
          (.term i)).eval (numOf v) = numOf v i ∧
      (Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array Polynomial)) fun i h done =>
        done.push
          ((p.nodes[i]'(by omega)).polynomial (fun a => done.getD a (.term a)) i)).size = n := by
    intro n
    induction n with
    | zero => intro _ i; simp [Polynomial.eval_term]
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
        exact polynomial_node_sound hget (hp i (by omega))
      · rw [← Array.getD_eq_getD_getElem?]; exact hget i
  exact (key p.nodes.size le_rfl i).1

end Eremos
