import Eremos.Circuit.Engine
import Eremos.Cover.Search
import Eremos.Repair

/-!
# The solver

Tries each engine in turn, with few steps at first, and then with more.
`verification/EremosProofs/Correct.lean` proves that a `sat` or `unsat` answer is correct
in the semantics of Logos.
-/

namespace Eremos

/-- Run engines until one answers. A model that is only suggested counts if it satisfies
the problem. -/
def runEngines (p : Problem) (limits : Limits) : List Engine → (reasons : List String) → Result
  | [], reasons => .unknown ("; ".intercalate reasons.reverse)
  | e :: es, reasons =>
    match e.run p limits with
    | .unsat => .unsat
    | .sat m => .sat m
    | .candidate m =>
      if p.holds m then .sat m
      else runEngines p limits es (s!"{e.name}: the model it found is wrong" :: reasons)
    | .unknown r => runEngines p limits es (s!"{e.name}: {r}" :: reasons)

/-- The engines, in the order they run. To add one, also prove it sound in
`verification/EremosProofs/Correct.lean`. -/
def engines : List Engine := [Repair.engine, Cover.engine, Circuit.engine]

/-- The engine with a share of the steps: 8 times as many in each round. It starts again
in each one, so the earlier rounds hardly count. -/
def Engine.inRound (e : Engine) (round : Nat) : Engine :=
  { e with run := fun p limits =>
      e.run p { limits with steps := min (min limits.steps e.most) (e.first * 8 ^ round) } }

/-- Run rounds until an engine answers or each has had all the steps that it may do. The last one
that is left gets them at once. -/
def runRounds (p : Problem) (limits : Limits) (es : List Engine) (round : Nat) :
    (more : Nat) → Result
  | 0 => runEngines p limits es []
  | more + 1 =>
    match runEngines p limits (es.map (·.inRound round)) [] with
    | .unknown reason =>
      match es.filter fun e => e.first * 8 ^ round < min limits.steps e.most with
      | [] => .unknown reason
      | [e] => runEngines p limits [e] []
      | rest => runRounds p limits rest (round + 1) more
    | result => result

/-- The rounds are there for the engines to take turns. One alone gets all the steps at once. -/
def solve (p : Problem) (limits : Limits := {}) : Result :=
  let chosen := engines.filter fun e => limits.engine.all (· == e.name)
  let able := chosen.filter (·.handles p)
  if p.wellFormed then
    if able.length ≤ 1 then runRounds p limits chosen 0 0 else runRounds p limits chosen 0 10
  else .unknown "the problem is not well-formed"

end Eremos
