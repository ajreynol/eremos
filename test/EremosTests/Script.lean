import Eremos.Script

/-!
# Tests of scripts

The commands, and what makes an answer `unknown`.
-/

namespace EremosTests.Script

open Eremos

def outputs (script : String) (lines : List String) : Bool := Script.output script == lines

/-- The script ends with an error, after the given output. -/
def fails (script : String) (before : List String := []) : Bool :=
  match (Script.output script).reverse with
  | last :: lines => last.startsWith "(error " && lines.reverse == before
  | [] => false

#guard outputs "" []
#guard outputs "(check-sat)" ["sat"]
#guard outputs "(assert false) (check-sat)" ["unsat"]
#guard outputs "(set-logic QF_LIA) (set-info :status sat) (set-option :produce-models true)
  (declare-const x Int) (declare-fun |b c| () Bool)
  (assert (and |b c| (= (* 2 x) (- 6)))) (check-sat) (get-model)"
  ["sat", "(\n  (define-fun |b c| () Bool true)\n  (define-fun x () Int (- 3))\n)"]
#guard outputs "(echo \"a \"\"b\"\"\") (exit) (check-sat)" ["\"a \"\"b\"\"\""]

/-! ## Scopes -/

#guard outputs "(declare-const p Bool) (assert p) (push) (assert (not p)) (check-sat) (pop)
  (check-sat)" ["unsat", "sat"]
#guard outputs "(push 2) (assert false) (pop) (check-sat) (assert false) (check-sat) (pop)
  (check-sat)" ["sat", "unsat", "sat"]
#guard outputs "(declare-const p Bool) (assert p) (check-sat-assuming ((not p))) (check-sat)"
  ["unsat", "sat"]
#guard outputs "(assert false) (reset-assertions) (check-sat)" ["sat"]
-- A name can have another sort, or another definition, after its scope ends.
#guard outputs "(push) (declare-const x Int) (assert (= x 1)) (pop) (declare-const x Bool)
  (assert x) (check-sat)" ["sat"]
#guard outputs "(push) (define-fun f ((x Int)) Int 1) (assert (= (f 0) 1)) (check-sat) (pop)
  (define-fun f ((x Int)) Int 2) (assert (= (f 0) 1)) (check-sat)" ["sat", "unsat"]
#guard outputs "(declare-const p Bool) (assert (! p :named n)) (assert (not n)) (check-sat)"
  ["unsat"]

/-! ## Declared sorts and functions -/

#guard outputs "(declare-sort U 0) (check-sat)" ["sat"]
#guard outputs "(declare-sort U 0) (declare-fun f (U) Int) (declare-const a U)
  (assert (and (<= (f a) 1) (<= 2 (f a)))) (check-sat)" ["unsat"]
-- There are no values yet for such a constant, so a model cannot be checked.
#guard outputs "(declare-sort U 0) (declare-const a U) (assert (= a a)) (check-sat)" ["unknown"]
#guard outputs "(define-sort I () Int) (declare-const x I) (assert (= x 1)) (check-sat)" ["sat"]
-- A sort ends with its scope. Another one can then have its name.
#guard outputs "(push) (declare-sort U 0) (pop) (define-sort U () Bool) (declare-const p U)
  (assert p) (check-sat)" ["sat"]
#guard outputs "(push) (declare-sort U 0) (pop) (declare-const a U) (check-sat)" ["unknown"]
#guard fails "(declare-sort U 0) (declare-sort U 0)"
#guard fails "(declare-sort Int 0)"
#guard fails "(declare-sort U 0) (declare-sort V 0) (declare-const a U) (declare-const b V)
  (assert (= a b))"
#guard fails "(declare-fun f (Int Bool) Int) (assert (= (f 1) 1))"
#guard fails "(declare-fun f (Int Bool) Int) (assert (= (f true 1) 1))"
#guard fails "(declare-fun f (Int) Int) (assert (= f 1))"

/-! ## Quantifiers -/

#guard outputs "(declare-sort U 0) (declare-fun P (U) Bool) (declare-fun f (U) U) (declare-const a U)
  (assert (forall ((x U)) (! (=> (P x) (P (f x))) :pattern ((P x))))) (assert (P a))
  (assert (not (P (f (f a))))) (check-sat)" ["unsat"]
-- An element that shows that a quantifier is false.
#guard outputs "(declare-sort U 0) (declare-fun P (U) Bool) (declare-fun Q (U) Bool)
  (assert (forall ((x U)) (=> (P x) (Q x)))) (assert (exists ((x U)) (P x)))
  (assert (forall ((x U)) (not (Q x)))) (check-sat)" ["unsat"]
-- The quantifier inside gets its own instance, for a witness that depends on `a`.
#guard outputs "(declare-sort U 0) (declare-fun R (U U) Bool) (declare-const a U)
  (assert (forall ((x U)) (exists ((y U)) (R x y)))) (assert (forall ((y U)) (not (R a y))))
  (check-sat)" ["unsat"]
-- No pattern has both variables, and one is in none.
#guard outputs "(declare-fun P (Int) Bool) (declare-fun Q (Int) Bool) (assert (P 1)) (assert (Q 2))
  (assert (forall ((x Int) (y Int) (z Int)) (=> (P x) (Q y) (= x y)))) (check-sat)" ["unsat"]
-- Arithmetic says that the arguments are equal, and no equation does.
#guard outputs "(declare-fun f (Int) Int) (declare-const x Int) (declare-const y Int)
  (assert (<= x y)) (assert (<= y (+ x (f 0)))) (assert (= (f 0) 0)) (assert (distinct (f x) (f y)))
  (check-sat)" ["unsat"]
-- Every sort has an element, but this says no more than that.
#guard outputs "(declare-sort U 0) (assert (forall ((x U)) false)) (check-sat)" ["unsat"]
#guard outputs "(declare-sort U 0) (assert (forall ((x U)) (= x x))) (check-sat)" ["unknown"]

/-! ## What Eremos does not support -/

#guard outputs "(declare-const x Real) (check-sat)" ["unknown"]
#guard outputs "(declare-sort U 1) (check-sat)" ["unknown"]
#guard outputs "(declare-const x Int) (assert (= (div x 0) 1)) (check-sat)" ["unknown"]
#guard outputs "(frobnicate) (check-sat)" ["unknown"]
#guard outputs "(set-option :global-declarations true) (check-sat)" ["unknown"]
-- It affects every later answer, also those after `pop`, until `reset`.
#guard outputs "(push) (declare-const r Real) (pop) (check-sat) (reset-assertions)
  (check-sat) (reset) (check-sat)" ["unknown", "unknown", "sat"]
#guard outputs "(check-sat-assuming (z)) (check-sat)" ["unknown", "unknown"]
#guard outputs "(get-value (x)) (check-sat)" ["unsupported", "sat"]

/-! ## Errors -/

#guard fails "(assert"
#guard fails "(assert 1) (check-sat)"
#guard fails "(assert (not)) (check-sat)"
#guard fails "(check-sat) (declare-const x Int) (declare-const x Int) (check-sat)" ["sat"]
#guard fails "(declare-const and Bool)"
#guard fails "(define-fun f () Int true)"
#guard fails "(define-fun f ((x Int) (x Int)) Int x)"
#guard fails "(pop)"
#guard fails "(push) (pop 2)"
#guard fails "(assert true false)"
#guard fails "x"
#guard fails "(get-model)"
#guard fails "(assert false) (check-sat) (get-model)" ["unsat"]
-- A model is that of the last answer, if nothing has changed since.
#guard fails "(check-sat) (assert false) (get-model)" ["sat"]

end EremosTests.Script
