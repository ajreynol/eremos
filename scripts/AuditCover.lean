import Eremos.Script

/-!
Run with scripts/audit-cover.sh. Look at the result of Cover.rounds before
Cover.attempt discards the trace. Use one search with term generation enabled.
-/

open Eremos Eremos.Cover

namespace AuditCover

def steps (label : String) (p : Problem) (trace : Array Step) (verbose : Bool) : IO Unit := do
  let mut shrinks := 0
  let mut learned := 0
  let mut axioms := 0
  let mut instances := 0
  let mut witnesses := 0
  for step in trace do
    match step with
    | .shrink _ => shrinks := shrinks + 1
    | .learn .. => learned := learned + 1
    | .assume _ a =>
      axioms := axioms + 1
      if let .instance i := a then
        instances := instances + 1
        if i.isWitness p then witnesses := witnesses + 1
  IO.println s!"  {label}  steps={trace.size} shrink={shrinks} learn={learned} assume={axioms} \
    instances={instances} witnesses={witnesses}"
  if verbose then
    IO.println s!"    assertions {repr p.asserts}"
    for n in p.nodes, i in [:p.nodes.size] do IO.println s!"    node {i}  {repr n}"
    for step in trace, i in [:trace.size] do IO.println s!"    step {i}  {repr step}"

def accepted (answer evidence : String) (ok : Bool) : IO Bool := do
  unless ok do throw (IO.userError s!"{evidence} rejected")
  IO.println s!"  {answer}  {evidence} accepted"
  return true

def unknown (reason : String) : IO Bool := do
  IO.println s!"  unknown  {reason}"
  return false

/-- The default limit is that of the first round, which depends on the problem. -/
def audit (script : Script) (limit : Option Nat) (verbose : Bool) : IO Bool := do
  let p := Reader.problem script.builder script.asserts
  unless p.wellFormed do throw (IO.userError "ill-formed problem")
  let quantifiers := p.nodes.filter (·.op matches .forall ..)
  IO.println s!"  input  assertions={p.asserts.size} nodes={p.nodes.size} quantifiers={quantifiers.size}"
  let ctx : Context := { problem := { p with nodes := #[] }, added := p.nodes.size, rich := true }
  let limit := limit.getD (Cover.engine.first p)
  let (verdict, g, s) := (rounds p limit (Graph.ofProblem p) 0 #[] ctx {} true).result
  let q := p.extend (g.nodes.extract p.nodes.size)
  IO.println s!"  search  work={s.work} added_nodes={q.nodes.size - p.nodes.size} \
    conflicts={s.conflicts} models_examined={s.models}"
  match verdict with
  | .refuted =>
    steps "refutation" q s.steps verbose
    accepted "unsat" "refutation" (q.wellFormed && Eremos.Cover.check q g.index s.steps)
  | .model m cert =>
    steps "model search" q s.steps verbose
    if verbose then IO.println (Printer.showModel script.builder m)
    match cert with
    | none => accepted "sat" "model evaluation" (p.holds m)
    | some c =>
      -- Model certification has its own nodes and refutes a different assertion.
      steps "certificate" { p.extend c.nodes with asserts := #[c.root] } c.steps verbose
      accepted "sat" "model certificate" (c.check p m)
  | .unknown reason =>
    steps "unfinished search" q s.steps verbose
    unknown reason
  | .found _ => throw (IO.userError "unexpected unexamined model")

/-- Intercept queries before Script.step calls solve. Use the ordinary command loop
for declarations, assertion scopes and resets. -/
def assumptions : Sexp → Option (List Sexp)
  | .list [.reserved "check-sat"] | .list [.symbol "check-sat"] => some []
  | .list [.reserved "check-sat-assuming", .list ts]
  | .list [.symbol "check-sat-assuming", .list ts] => some ts
  | _ => none

def run (input : ByteArray) (limit : Option Nat) (verbose : Bool) : IO UInt32 := do
  let mut s : Script := {}
  let mut pos := 0
  let mut count := 0
  let mut status : UInt32 := 0
  repeat
    let (cmd, next) ← match Sexp.next input pos with
      | .error e => throw (IO.userError s!"line {Sexp.lineOf input e.pos}: {e.message}")
      | .ok none => break
      | .ok (some pair) => pure pair
    let query := assumptions cmd
    let outcome := match query with
      | none => s.step cmd
      | some ts => s.read (ts.mapM (Reader.readTerm · .bool)) fun extra t =>
          .continue { t with asserts := t.asserts ++ extra.toArray } []
    match outcome with
    | .exit => break
    | .error msg => throw (IO.userError s!"line {Sexp.lineOf input (Sexp.skip input pos)}: {msg}")
    | .continue t _ =>
      if query.isSome then
        count := count + 1
        IO.println s!"check {count}"
        let ok ← match t.blocked with
          | some reason => unknown reason
          | none => audit t limit verbose
        unless ok do status := 3
        s := { t with asserts := s.asserts }
      else s := t
    | .answer t _ => s := t
    pos := next
  if count == 0 then throw (IO.userError "no check-sat or check-sat-assuming command")
  return status

end AuditCover

def main (args : List String) : IO UInt32 := do
  let [steps, trace] := args | throw (IO.userError "run scripts/audit-cover.sh")
  let limit := if steps == "default" then none else some steps.toNat!
  AuditCover.run (← (← IO.getStdin).readBinToEnd) limit (trace == "yes")
