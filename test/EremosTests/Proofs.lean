import Eremos.ProofPrinter

/-!
# Tests of printed proofs

`scripts/check-proofs.py` lets Ethos check proofs. This is about which question a proof belongs to, and what the
statistics say about it.
-/

namespace EremosTests.Proofs

open Eremos

/-- Run a script. Returns a proof for each answer, if there is one. -/
def run (script : String) : List (Option (Except String ProofPrinter.Printed)) :=
  let input := script.toUTF8
  let print (line : String) : StateM (Option (Unit → Proof) × Array (Option (Except String ProofPrinter.Printed))) Unit :=
    modify fun (proof, all) =>
      if ["sat", "unsat", "unknown"].contains line then
        (none, all.push (proof.map fun p => ProofPrinter.print input (p ()) all.size))
      else (proof, all)
  let tell (e : Event) := modify fun (proof, all) => (e.proof <|> proof, all)
  let (_, _, all) := (Script.run input {} print (fun _ => pure ()) tell).run (none, #[])
  all.toList

/-- The assertions in each proof. -/
def assertions (script : String) : List (List String) :=
  (run script).map fun
    | some (.ok printed) => printed.lines.toList.filter (·.startsWith "(assume @a")
    | some (.error e) => [e]
    | none => []

-- A proof has the assertions that are in force when the question is asked.
#guard assertions "(declare-const x Int) (assert (> x 5)) (check-sat) (push 1) (assert (< x 3)) (check-sat) (pop 1)
  (check-sat-assuming ((< x 2))) (assert (< x 1)) (check-sat)" ==
  [[], ["(assume @a0 (> x 5))", "(assume @a1 (< x 3))"], ["(assume @a0 (> x 5))", "(assume @a1 (< x 2))"],
    ["(assume @a0 (> x 5))", "(assume @a1 (< x 1))"]]

-- After `pop`, a name can stand for something else. Then it is not replaced by its old definition.
#guard assertions "(declare-const x Int) (push 2) (define-fun c () Int 3) (assert (and (< x c) (> x c))) (check-sat)
  (pop 2) (declare-const c Int) (assert (and (< x c) (> x c))) (check-sat)" ==
  [["(assume @a0 (and (< x 3) (> x 3)))"], ["(assume @a0 (and (< x c) (> x c)))"]]

-- Nothing is left after `reset`.
#guard assertions "(declare-const x Int) (push 1) (assert (> x 5)) (assert (< x 3)) (check-sat) (reset)
  (declare-const x Bool) (assert x) (assert (not x)) (check-sat)" ==
  [["(assume @a0 (> x 5))", "(assume @a1 (< x 3))"], ["(assume @a0 x)", "(assume @a1 (not x))"]]

/-- The statistics of a proof, as the program makes them. -/
def statistics (script : String) : List String :=
  let printed := (run script).filterMap fun
    | some (.ok printed) => some printed
    | _ => none
  let events := printed.flatMap fun p => { phase := .start, part := "proof" } :: p.events
  (events.foldl (init := { start := 0 }) fun (s : Statistics) e => s.add e 0).lines 0

-- They count the rules of all proofs, and only the assertions that these need.
#guard ["proof::assertions = 4", "proof::made = 2", "proof::rules = { exclude: 2, instance: 2, read: 4 }",
  "proof::rules::total = 8"].all (statistics "(declare-fun f (Int) Int) (declare-const a Int) (assert (> a 7))
    (assert (forall ((x Int)) (>= (f x) x))) (assert (< (f a) a)) (check-sat) (check-sat)").contains

-- A step without a rule says what is missing.
#guard (match ProofPrinter.print "(check-sat)".toUTF8 (.todo {} "engine") with
  | .ok printed => (printed.rules.toList, printed.missing.toList)
  | .error e => ([(e, 0)], [])) == ([("todo", 1)], [("engine", 1)])

end EremosTests.Proofs
