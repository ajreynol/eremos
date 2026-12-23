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

/-! ## What Eremos does not support -/

#guard outputs "(declare-const x Real) (check-sat)" ["unknown"]
#guard outputs "(declare-fun f (Int) Int) (assert false) (check-sat)" ["unknown"]
#guard outputs "(declare-sort U 0) (check-sat)" ["unknown"]
#guard outputs "(declare-const x Int) (assert (= (div x 0) 1)) (check-sat)" ["unknown"]
#guard outputs "(frobnicate) (check-sat)" ["unknown"]
#guard outputs "(set-option :global-declarations true) (check-sat)" ["unknown"]
-- It affects every later answer, also those after `pop`, until `reset`.
#guard outputs "(push) (assert (forall ((x Int)) true)) (pop) (check-sat) (reset-assertions)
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
