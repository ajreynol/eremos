import Eremos.Circuit.Engine
import Eremos.Cover.Engine
import Eremos.Repair
import Eremos.Rewrite

/-!
# The solver

Tries each engine in turn, with few steps at first, and then with more.
`verification/EremosProofs/Correct.lean` proves that a `sat` or `unsat` answer is correct
in the semantics of Logos.
-/

namespace Eremos

/-- What a claim is worth. A model that is only suggested counts if it satisfies the problem. -/
def Claim.settle (p : Problem) : Claim → Result
  | .unsat => .unsat
  | .sat m => .sat m
  | .candidate m => if p.holds m then .sat m else .unknown "the model it found is wrong"
  | .unknown r | .hopeless r => .unknown r

/-- How many steps an engine may do: 8 times as many in each round, or all of them. It starts again
in each one, so the earlier rounds hardly count. -/
def Engine.share (e : Engine) (p : Problem) (limits : Limits) : (round : Option Nat) → Nat
  | none => limits.steps
  | some round => min (min limits.steps e.most) (e.first p * 8 ^ round)

/-- What to call an answer in an event, with the reason if there is none. -/
def Result.words : Result → List (String × String)
  | .sat _ => [("answer", "sat")]
  | .unsat => [("answer", "unsat")]
  | .unknown r => [("answer", "unknown"), ("reason", s!"\"{r}\"")]

/-- Run engines until one answers. `hopeless` has the names of those that more steps would not help. -/
def runEngines (p : Problem) (limits : Limits) (round : Option Nat) : List Engine →
    (reasons : List String) → (hopeless : List String := []) → Traced (Result × List String)
  | [], reasons, hopeless => return (.unknown ("; ".intercalate reasons.reverse), hopeless)
  | e :: es, reasons, hopeless => do
    let steps := e.share p limits round
    tell {
      phase := .start, part := e.name, words := [("limit", toString steps)], counts := [("runs", 1)] }
    let claim ← e.run p { limits with steps }
    let result := claim.settle p
    tell {
      phase := .finish, part := e.name, words := result.words
      counts := [("answers", if result matches .unknown _ then 0 else 1)] }
    match result with
    | .unknown r =>
      runEngines p limits round es (s!"{e.name}: {r}" :: reasons)
        (if claim matches .hopeless _ then e.name :: hopeless else hopeless)
    | _ => return (result, hopeless)

/-- The engines, in the order they run. To add one, also prove it sound in
`verification/EremosProofs/Correct.lean`. -/
def engines : List Engine := [Repair.engine, Cover.engine, Circuit.engine]

/-- Run rounds until an engine answers or each has had all the steps that it may do. The last one
that is left gets them at once. -/
def runRounds (p : Problem) (limits : Limits) (es : List Engine) (round : Nat) :
    (more : Nat) → Traced Result
  | 0 => return (← runEngines p limits none es []).1
  | more + 1 => do
    tell { phase := .note, part := "round", words := [("number", toString (round + 1))], counts := [("rounds", 1)] }
    match ← runEngines p limits (some round) es [] with
    | (.unknown reason, hopeless) =>
      match es.filter fun e => e.first p * 8 ^ round < min limits.steps e.most &&
          !hopeless.contains e.name with
      | [] => return .unknown reason
      | [e] => return (← runEngines p limits none [e] []).1
      | rest => runRounds p limits rest (round + 1) more
    | (result, _) => return result

/-- What the engines work on. The conditions always hold, but it is easier to check them than to prove that. -/
def Problem.prepared (p : Problem) : Problem :=
  let q := p.recognize
  let q := if q.wellFormed then q else p
  let used := q.needed
  let r := q.restrict used
  if q.isClosed used && r.wellFormed then r else q

/-- What a problem has. -/
def Problem.size (p : Problem) : List (String × Nat) :=
  [("assertions", p.asserts.size), ("terms", p.nodes.size),
   ("quantifiers", (p.nodes.filter (·.op.binds.isSome)).size)]

/-- Solve a problem, and tell how. The rounds are there for the engines to take turns. One alone gets all
the steps at once. -/
def solveTraced (p : Problem) (limits : Limits := {}) : Traced Result := do
  if p.wellFormed then
    tell { part := "read", counts := ("checks", 1) :: p.size }
    let q := p.prepared
    tell { part := "prepare", words := [("terms", toString q.nodes.size)] }
    let chosen := engines.filter fun e => limits.engine.all (· == e.name)
    let able := chosen.filter (·.handles q)
    if able.length ≤ 1 then runRounds q limits chosen 0 0 else runRounds q limits chosen 0 10
  else return .unknown "the problem is not well-formed"

/-- The solver. The program runs `solveTraced`, whose result this is. -/
def solve (p : Problem) (limits : Limits := {}) : Result := (solveTraced p limits).result

end Eremos
