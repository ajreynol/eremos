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

/-- Run engines until one answers. A model that is only suggested counts if it satisfies
the problem. `hopeless` has the names of those that more steps would not help. -/
def runEngines (p : Problem) (limits : Limits) : List Engine → (reasons : List String) →
    (hopeless : List String := []) → Result × List String
  | [], reasons, hopeless => (.unknown ("; ".intercalate reasons.reverse), hopeless)
  | e :: es, reasons, hopeless =>
    match e.run p limits with
    | .unsat => (.unsat, hopeless)
    | .sat m => (.sat m, hopeless)
    | .candidate m =>
      if p.holds m then (.sat m, hopeless)
      else runEngines p limits es (s!"{e.name}: the model it found is wrong" :: reasons) hopeless
    | .unknown r => runEngines p limits es (s!"{e.name}: {r}" :: reasons) hopeless
    | .hopeless r => runEngines p limits es (s!"{e.name}: {r}" :: reasons) (e.name :: hopeless)

/-- The engines, in the order they run. To add one, also prove it sound in
`verification/EremosProofs/Correct.lean`. -/
def engines : List Engine := [Repair.engine, Cover.engine, Circuit.engine]

/-- The engine with a share of the steps: 8 times as many in each round. It starts again
in each one, so the earlier rounds hardly count. -/
def Engine.inRound (e : Engine) (round : Nat) : Engine :=
  { e with run := fun p limits =>
      e.run p { limits with steps := min (min limits.steps e.most) (e.first p * 8 ^ round) } }

/-- Run rounds until an engine answers or each has had all the steps that it may do. The last one
that is left gets them at once. -/
def runRounds (p : Problem) (limits : Limits) (es : List Engine) (round : Nat) :
    (more : Nat) → Result
  | 0 => (runEngines p limits es []).1
  | more + 1 =>
    match runEngines p limits (es.map (·.inRound round)) [] with
    | (.unknown reason, hopeless) =>
      match es.filter fun e => e.first p * 8 ^ round < min limits.steps e.most &&
          !hopeless.contains e.name with
      | [] => .unknown reason
      | [e] => (runEngines p limits [e] []).1
      | rest => runRounds p limits rest (round + 1) more
    | (result, _) => result

/-- What the engines work on. The conditions always hold, but it is easier to check them than to prove that. -/
def Problem.prepared (p : Problem) : Problem :=
  let q := p.recognize
  let q := if q.wellFormed then q else p
  let used := q.needed
  let r := q.restrict used
  if q.isClosed used && r.wellFormed then r else q

/-- The rounds are there for the engines to take turns. One alone gets all the steps at once. -/
def solve (p : Problem) (limits : Limits := {}) : Result :=
  if p.wellFormed then
    let q := p.prepared
    let chosen := engines.filter fun e => limits.engine.all (· == e.name)
    let able := chosen.filter (·.handles q)
    if able.length ≤ 1 then runRounds q limits chosen 0 0 else runRounds q limits chosen 0 10
  else .unknown "the problem is not well-formed"

end Eremos
