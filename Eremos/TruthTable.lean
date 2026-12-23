import Cpc.SmtSyntax

/-!
# Refuting Boolean formulas by truth table

The smallest procedure that carries Eremos's guarantee. It tries every
assignment to the Boolean constants of a term, and it is exponential in their
number. It exists to exercise the path from an algorithm to a theorem about
Logos's semantics, not to solve problems.

`verification/EremosProofs/TruthTable.lean` proves that `refute t = true` means
that `t` is false in every model.
-/

namespace Eremos.TruthTable

open Smtm SmtEval

/-- The Boolean constants of `t`, outside the subterms that `eval` rejects. -/
def atoms : SmtTerm → List native_String
  | .UConst s .Bool => [s]
  | .not a => atoms a
  | .and a b | .or a b => atoms a ++ atoms b
  | _ => []

/-- The value of `t` when the constants in `trues` are true and the others in
`known` are false. The result is `none` if `t` has an operator this procedure
does not handle, or a constant outside `known`. -/
def eval (known trues : List native_String) : SmtTerm → Option Bool
  | .Boolean b => some b
  | .UConst s .Bool => if s ∈ known then some (decide (s ∈ trues)) else none
  | .not a => do
    let x ← eval known trues a
    return !x
  | .and a b => do
    let x ← eval known trues a
    let y ← eval known trues b
    return x && y
  | .or a b => do
    let x ← eval known trues a
    let y ← eval known trues b
    return x || y
  | _ => none

/-- All sublists of a list. -/
def sublists : List native_String → List (List native_String)
  | [] => [[]]
  | s :: l => sublists l ++ (sublists l).map (s :: ·)

/-- Whether `t` is false under every assignment to its Boolean constants.
`false` means only that this procedure did not refute `t`. -/
def refute (t : SmtTerm) : Bool :=
  let known := atoms t
  (sublists known).all fun trues => eval known trues t == some false

end Eremos.TruthTable
