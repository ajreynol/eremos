import Eremos.Cells

/-!
# The solver

Tries each engine in turn. `verification/EremosProofs/Correct.lean` proves that a
`sat` or `unsat` answer is correct in the semantics of Logos.
-/

namespace Eremos

/-- Run engines until one answers. A model counts only if it satisfies the
problem. -/
def runEngines (p : Problem) (limits : Limits) : List Engine → (reasons : List String) → Result
  | [], reasons => .unknown ("; ".intercalate reasons.reverse)
  | e :: es, reasons =>
    match e.run p limits with
    | .unsat => .unsat
    | .sat m =>
      if p.holds m.assignment then .sat m
      else runEngines p limits es (s!"{e.name}: the model it found is wrong" :: reasons)
    | .unknown r => runEngines p limits es (s!"{e.name}: {r}" :: reasons)

/-- The engines, in the order they run. To add one, also prove it sound in
`verification/EremosProofs/Correct.lean`. -/
def engines : List Engine := [Cells.engine]

def solve (p : Problem) (limits : Limits := {}) : Result :=
  if p.wellFormed then runEngines p limits engines []
  else .unknown "the problem is not well-formed"

end Eremos
