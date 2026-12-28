import Eremos.Cover.Lines
import Eremos.Cover.TextAxioms

/-!
# Why the axioms about strings hold

Each axiom in `Eremos/Cover/TextAxioms.lean` is a clause. Its members are assumed to be false here, and the rules for
strings lead to a contradiction:

* The meaning of an operator is one rule for each clause, or two. What the rule needs follows from the
  assumptions.
* A chain of characters is a path of equations between terms `(str.substr t p 1)`.
* A form of a string gives an expression that matches it, by one rule for each part of the form. The rule `no_word`
  says that this expression matches nothing with the lengths in question.

The length of a string is a sum of those of its parts, for `linear` as for the checker. So this does not need
any rules.
-/

namespace Eremos.Cover.Explain

open Proof (Fact Says Arg Line)

/-! ## Inequalities -/

/-- `a ≤ b`. This is printed in the same way whether these are literals or not. -/
def atMost (a b : Nat) : M Fact := return .holds (← mkNode .le [a, b]) true

/-- `a < b`, as the opposite of `b ≤ a`. -/
def lessThan (a b : Nat) : M Fact := return .holds (← mkNode .le [b, a]) false

def number (n : Int) : M Nat := mkNode (.int n) []

def lengthOf (t : Nat) : M Nat := mkNode (.text .length) [t]

/-- The weights for which all terms of some sums cancel, if there is only one way up to a factor. -/
def cancelling (sums : List Quotient) : Option (List Rat) := Id.run do
  let n := sums.length
  let coefficient (i : Nat) (x : Quotient) : Rat := match x.sum.terms.find? (·.1 == i) with
    | some (_, a) => mkRat a x.den
    | none => 0
  let terms := (sums.flatMap fun x => x.sum.terms.map (·.1)).eraseDups
  -- The rows that are done, each with the column of its first number, which is one.
  let mut done : List (Nat × List Rat) := []
  for i in terms do
    let start := sums.map (coefficient i)
    let row := done.foldl (init := start) fun row (k, other) =>
      row.zipWith (fun a b => a - row.getD k 0 * b) other
    if let some k := row.findIdx? (· != 0) then
      let q := row.getD k 0
      let row := row.map (· / q)
      done := (k, row) :: done.map fun (l, other) => (l, other.zipWith (fun a b => a - other.getD k 0 * b) row)
  let [free] := (List.range n).filter fun k => !done.any (·.1 == k) | return none
  return some ((List.range n).map fun k => match done.find? (·.1 == k) with
    | some (_, row) => -row.getD free 0
    | none => if k == free then 1 else 0)

/-- The sum that a line says something of, as the rule `linear` uses it. -/
def sumOfLine (line : Nat) : M Quotient := do
  let (x, isEquation) ← inequalityOf (← factOf line)
  return (← if isEquation then pure x else x.round).sum

/-- Say a contradiction from lines that are all needed for it. -/
def allFalse (lines : List Nat) : M Nat := do
  let some weights := cancelling (← lines.mapM sumOfLine) | failure
  sumFalse (lines.zip weights) <|> sumFalse (lines.zip (weights.map (-·)))

/-- Say a comparison because of lines that are all needed for it. -/
def allImply (f : Fact) (lines : List Nat) : M Nat := do
  let goal := (← (← inequalityOf f.opposite).1.round).sum
  let some weights := cancelling (goal :: (← lines.mapM sumOfLine)) | failure
  let w :: weights := weights | failure
  if w == 0 then failure
  linear f (lines.zip (weights.map (· / w)))

/-- Up to `n` of some lines. -/
def choices : Nat → List Nat → List (List Nat)
  | 0, _ | _, [] => [[]]
  | n + 1, line :: lines => (choices n lines).map (line :: ·) ++ choices (n + 1) lines

/-- Up to four of the lines that say something of numbers, the smallest choices first. A line without terms only matters
if it is false. -/
def choicesOf (lines : List Nat) : M (List (List Nat)) := do
  let lines ← lines.eraseDups.filterM fun line => (do
    let (x, isEquation) ← inequalityOf (← factOf line)
    return !x.sum.sum.terms.isEmpty || x.isFalse || (isEquation && x.sum.sum.const != 0)) <|> return false
  return (choices 4 lines).mergeSort fun a b => a.length ≤ b.length

/-- Say that a comparison of numbers holds because of some of these lines. -/
def derive (f : Fact) (lines : List Nat) : M Nat := need f <|> do
  firstOf ((← choicesOf lines).map (allImply f))

/-- Say that some of these lines contradict each other. -/
def contradict (lines : List Nat) : M Unit := do
  refute (← firstOf ((← choicesOf lines).map allFalse))

/-- Say that a term is a number, because it is at most and at least that. -/
def equalTo (t : Nat) (n : Int) (lines : List Nat) : M Nat := do
  pin t (← number n) [← derive (.most t n) lines, ← derive (.least t n) lines]

/-- Say that two terms are the same number. -/
def equalNumbers (a b : Nat) (lines : List Nat) : M Nat := do
  if let some ⟨.int n, _⟩ ← node b then return ← equalTo a n lines
  if let some ⟨.int n, _⟩ ← node a then
    let line ← equalTo b n lines
    return ← connect [(b, a, line)] a b
  let e := Fact.holds (← mkEq a b) true
  say "pin" e [← derive (← atMost a b) lines, ← derive (← atMost b a) lines]

/-! ## Equations of strings -/

/-- Say an equation of two terms by a rule. -/
def sayEqual (rule : String) (a b : Nat) (premises : List Nat) (args : List Arg := []) : M Nat := do
  say rule (.holds (← mkEq a b) true) premises args

/-- The equation in the line, which is one of `a` and `b`, contradicts an assumption about the node `e`, which
says the same with the sides in any order. -/
def refuteEqual (e a b line : Nat) : M Unit := do
  let some ⟨.eq, [x, y]⟩ ← node e | failure
  let line ← if x == a && y == b then pure line
    else if x == b && y == a then connect [(a, b, line)] x y
    else failure
  refute (← sayFalse "clash" [line, ← need (.holds e false)])

/-- The equation that the node `e` says, with `a` on the left side. -/
def equationFrom (e a : Nat) : M (Nat × Nat) := do
  let some ⟨.eq, [x, y]⟩ ← node e | failure
  let line ← need (.holds e true)
  if x == a then return (y, line)
  if y == a then return (x, ← connect [(x, y, line)] y x)
  failure

/-- The characters of a literal. -/
def textOf (t : Nat) : M Text := do
  let some ⟨.text (.literal s), _⟩ ← node t | failure
  return s

/-- Say that two terms are equally long, because they are equal. -/
def sameLength (a b line : Nat) : M Nat := do
  congruence [(a, b, line)] (← lengthOf a) (← lengthOf b)

/-- The value of an operator on literals. -/
def computed (t : Nat) : M (Nat × Nat) := do
  let some ⟨.text op, args⟩ ← node t | failure
  let values ← args.mapM fun a => do
    match ← node a with
    | some ⟨.text (.literal s), _⟩ => return Val.text s
    | some ⟨.int n, _⟩ => return .int n
    | _ => failure
  let value ← match op.eval values with
    | some (.text s) => mkNode (.text (.literal s)) []
    | some (.int n) => number n
    | _ => failure
  let e := Fact.holds (← mkEq t value) true
  return (value, ← say "evaluate" e [] [.fact e])

/-! ## What the operators mean -/

/-- Say a contradiction from what an operator means. The lines in `hints` say the opposites of the members of the
clause. -/
def explainMeaning (hints : List Nat) (m : Meaning) : M Unit := do
  let n0 ← number 0
  let n1 ← number 1
  -- Lines that follow from the assumptions.
  let given (f : Fact) : M Nat := derive f hints
  let nonneg (t : Nat) : M Nat := do given (← atMost n0 t)
  let negative (t : Nat) : M Nat := do given (← lessThan t n0)
  let end_ (line : Nat) : M Unit := contradict (line :: hints)
  match m with
  | .length _ => contradict hints
  | .equal e =>
    let some ⟨.eq, [a, b]⟩ ← node e | failure
    end_ (← sameLength a b (← need (.holds e true)))
  | .branch r =>
    let (x, line) ← branch r true <|> branch r false
    end_ (← sameLength r x line)
  | .part r =>
    let some ⟨.text .substr, [s, i, n]⟩ ← node r | failure
    let (x, y) := (← lengthOf r, ← lengthOf s)
    let ending ← mkNode .add [i, x]
    let some_ : M Nat := do given (← lessThan n0 x)
    firstOf [
      do end_ (← say "part_short" (← atMost x y) [] [.term r]),
      do end_ (← say "part_start" (← atMost n0 i) [← some_]),
      do end_ (← say "part_end" (← atMost ending y) [← some_]),
      do end_ (← say "part_count" (← atMost x n) [← some_]),
      do end_ (← say "part_full" (← atMost y ending) [← nonneg i, ← given (← lessThan x n)])]
  | .found r m e =>
    let some ⟨.text .indexOf, [s, u, i]⟩ ← node r | failure
    let line ← nonneg r
    firstOf [
      do end_ (← say "index_start" (← atMost i r) [line]),
      do end_ (← say "index_low" (← atMost n0 i) [line]),
      do end_ (← say "index_end" (← atMost (← mkNode .add [r, ← lengthOf u]) (← lengthOf s)) [line]),
      do refuteEqual e m u (← sayEqual "index_part" m u [line] [.term m])]
  | .first r m e =>
    let some ⟨.text .indexOf, [s, u, i]⟩ ← node r | failure
    let some ⟨.text .substr, [_, j, _]⟩ ← node m | failure
    let (w, line) ← equationFrom e m
    unless w == u do failure
    let ending ← atMost (← mkNode .add [j, ← lengthOf u]) (← lengthOf s)
    let premises := [line, ← nonneg i, ← given (← atMost i j), ← given ending]
    firstOf [
      do end_ (← say "index_found" (← atMost n0 r) premises),
      do end_ (← say "index_first" (← atMost r j) premises)]
  | .contains c r =>
    let some ⟨.text .contains, [s, u]⟩ ← node c | failure
    let index ← mkNode (.text .indexOf) [s, u, n0]
    unless index == r do failure
    let test ← mkNode .le [n0, r]
    let line ← sayEqual "contained" c test [] [.term s, .term u]
    let value := (← factsAt c).any (·.1 == .holds c true)
    end_ (← transferLine (← connect [(c, test, line)] test c) (.holds test value) (← need (.holds c value)))
  | .replace r k same other _ _ =>
    let some ⟨.text .replace, [s, u, v]⟩ ← node r | failure
    unless k == (← mkNode (.text .indexOf) [s, u, n0]) do failure
    firstOf [
      do refuteEqual same r s (← sayEqual "replace_none" r s [← negative k] [.term v]),
      do
        let some ⟨.eq, [_, w]⟩ ← node other | failure
        refuteEqual other r w (← sayEqual "replace_first" r w [← nonneg k] [.fact (.holds (← mkEq r w) true)])]
  | .replaceAll r k same =>
    let some ⟨.text .replaceAll, [s, u, v]⟩ ← node r | failure
    unless k == (← mkNode (.text .indexOf) [s, u, n0]) do failure
    let empty ← lengthOf u
    firstOf [
      do refuteEqual same r s (← sayEqual "replace_all_none" r s [← negative k] [.term v]),
      do refuteEqual same r s (← sayEqual "replace_all_empty" r s [← given (← atMost empty n0)] [.term r])]
  | .next r k other _ _ =>
    let some ⟨.text .replaceAll, [s, u, _]⟩ ← node r | failure
    unless k == (← mkNode (.text .indexOf) [s, u, n0]) do failure
    let some ⟨.eq, [_, w]⟩ ← node other | failure
    let filled ← given (← lessThan n0 (← lengthOf u))
    refuteEqual other r w (← sayEqual "replace_all_first" r w [← nonneg k, filled] [.fact (.holds (← mkEq r w) true)])
  | .code r e =>
    let some ⟨.text .toCode, [s]⟩ ← node r | failure
    let x ← lengthOf s
    firstOf [
      do end_ (← sayEqual "code_length" x n1 [← nonneg r]),
      do end_ (← say "code_of_one" (← atMost n0 r) [← equalTo x 1 hints]),
      do
        let c ← mkNode (.text .ofCode) [r]
        refuteEqual e c s (← sayEqual "code_string" c s [← nonneg r])]
  | .character r c =>
    let some ⟨.text .ofCode, [n]⟩ ← node r | failure
    let x ← lengthOf r
    let last ← number Text.maxChar
    let some_ : M Nat := do given (← lessThan n0 x)
    let code (r : Nat) : M Nat := do
      sayEqual "string_of_code" r n [← nonneg n, ← given (← atMost n last)]
    firstOf [
      do end_ (← say "string_short" (← atMost x n1) [] [.term r]),
      do
        let c ← mkNode (.text .toCode) [r]
        let line ← code c
        let low ← derive (← atMost n0 c) (line :: hints)
        end_ (← sayEqual "code_length" x n1 [low]),
      do end_ (← say "string_code_low" (← atMost n0 n) [← some_]),
      do end_ (← say "string_code_high" (← atMost n last) [← some_]),
      do
        let some ⟨.text .toCode, _⟩ ← node c | failure
        end_ (← code c)]
  | .number r m =>
    let some ⟨.text .toInt, [s]⟩ ← node r | failure
    let test ← mkNode .le [n0, r]
    firstOf [
      do end_ (← say "number_length" (← atMost n1 (← lengthOf s)) [← nonneg r]),
      do
        let some ⟨.text (.member _), _⟩ ← node m | failure
        let line ← sayEqual "number_digits" m test [] [.term s]
        let value := (← factsAt m).any (·.1 == .holds m true)
        end_ (← transferLine (← connect [(m, test, line)] test m) (.holds test value) (← need (.holds m value)))]
  | .digit r c =>
    let some ⟨.text .toInt, [s]⟩ ← node r | failure
    let x ← lengthOf s
    firstOf [
      do
        let sum ← mkNode .add [r, ← number 48]
        end_ (← sayEqual "digit_code" c sum [← equalTo x 1 hints, ← nonneg r]),
      do
        let low ← given (← atMost (← number 48) c)
        end_ (← say "digit_number" (← atMost n0 r) [low, ← given (← atMost c (← number 57))]),
      do end_ (← below r x 1)]
  | .decimal r h l =>
    let some ⟨.text .toInt, [s]⟩ ← node r | failure
    let some ⟨.text .toInt, [u]⟩ ← node h | failure
    let some ⟨.text .toInt, [v]⟩ ← node l | failure
    firstOf [
      do
        let sum ← mkNode .add [← mkNode .mul [← number 10, h], l]
        end_ (← sayEqual "number_parts" r sum [← nonneg h, ← nonneg l] [.term s]),
      do
        let two ← given (← atMost (← number 2) (← lengthOf s))
        end_ (← say "number_start" (← atMost n0 h) [← nonneg r, two] [.term u]),
      do end_ (← say "number_last" (← atMost n0 l) [← nonneg r] [.term v])]
  | .short r k =>
    let some ⟨.text .toInt, [s]⟩ ← node r | failure
    end_ (← below r (← lengthOf s) k)
  | .numeral r m n =>
    let some ⟨.text .ofInt, [k]⟩ ← node r | failure
    let x ← lengthOf r
    firstOf [
      do end_ (← say "numeral_length" (← atMost n1 x) [← nonneg k]),
      do end_ (← say "numeral_empty" (← atMost x n0) [← negative k]),
      do
        let some ⟨.text (.member _), _⟩ ← node m | failure
        refute (← sayFalse "clash" [← say "numeral_form" (.holds m true) [← nonneg k], ← need (.holds m false)]),
      do
        let some ⟨.text .toInt, _⟩ ← node n | failure
        end_ (← sayEqual "numeral_number" n k [← nonneg k])]
  | .long r k =>
    let some ⟨.text .ofInt, [n]⟩ ← node r | failure
    let power ← number (10 ^ k : Nat)
    end_ (← say "numeral_below" (← atMost (← lengthOf r) (← number k)) [← given (← lessThan n power)] [.number k])
  | .difference e d =>
    let some ⟨.eq, [a, b]⟩ ← node e | failure
    let line ← need (.holds e false)
    let (x, y) := (← lengthOf a, ← lengthOf b)
    firstOf [
      do end_ (← say "strings_differ" (← atMost n0 d) [line]),
      do end_ (← say "differ_inside" (← lessThan d y) [line, ← given (← atMost x d)])]
  | .count e c last m n =>
    let some ⟨.eq, [_, _]⟩ ← node e | failure
    let character ← mkNode (.text (.literal [c])) []
    let line ← say "count" (.holds e false) []
      [.fact (.holds e true), .term character, .term (← mkNode (.bool last) []), .number m, .number n]
    refute (← sayFalse "clash" [line, ← need (.holds e true)])
  | .same r w e => refuteEqual e r w (← sayEqual "same_string" r w [] [.fact (.holds (← mkEq r w) true)])
where
  /-- A string with up to `k` characters stands for a number that is less than `10 ^ k`. -/
  below (r x k : Nat) : M Nat := do
    let power ← number (10 ^ k : Nat)
    say "number_below" (← lessThan r power) [← derive (← atMost x (← number k)) hints] [.term power]

/-! ## Characters at a position -/

/-- A position of a term. The lines `low` and `high` say that it is one: it is not negative, and less than
the length. -/
structure Place where
  term : Nat
  position : Nat
  low : Nat
  high : Nat

/-- The character at a position. -/
def characterAt (t p : Nat) : M Nat := do mkNode (.text .substr) [t, p, ← number 1]

/-- A term for a position. -/
def positionOf (x : Linear) : M Nat := match x.terms, x.const with
  | [], k => number k
  | [(t, 1)], 0 => return t
  | _, _ => ofLinear x

/-- Say that a position of a string with one character is `0`. -/
def Place.isFirst (here : Place) (length : Nat) : M Edges := do
  let n0 ← number 0
  if here.position == n0 then return []
  return [(here.position, n0, ← equalTo here.position 0 [here.low, here.high, length])]

/-- Say that a string is one character because its code is known: the character, and the equation. -/
def ofKnownCode (t c : Nat) (hints : List Nat) : M (Nat × Nat) := do
  let code ← mkNode (.text .toCode) [t]
  let character ← mkNode (.text (.literal [c])) []
  return (character, ← sayEqual "code_known" t character [← equalTo code c hints])

/-- Go to the next place. The equation says that it has the same character. -/
def explainHop (tt : TextTables) (hints : List Nat) (here : Place) (hop : Hop) : M (Place × Edges) := do
  let n0 ← number 0
  let from_ ← characterAt here.term here.position
  let given (f : Fact) : M Nat := derive f (here.low :: here.high :: hints)
  match hop with
  | .equal e =>
    let (b, line) ← equationFrom e here.term
    let there ← characterAt b here.position
    let same ← congruence [(here.term, b, line)] from_ there
    let length ← sameLength here.term b line
    let high ← derive (← lessThan here.position (← lengthOf b)) [length, here.high]
    return ({ here with term := b, high }, [(from_, there, same)])
  | .first =>
    let some ⟨.text .append, [a, _]⟩ ← node here.term | failure
    let high ← given (← lessThan here.position (← lengthOf a))
    let there ← characterAt a here.position
    let line ← sayEqual "character_first" from_ there [high] [.term here.term]
    return ({ here with term := a, high }, [(from_, there, line)])
  | .second =>
    let some ⟨.text .append, [a, b]⟩ ← node here.term | failure
    let some x := tt.length a | failure
    let after ← given (← atMost (← lengthOf a) here.position)
    let position ← positionOf ((← linearOf here.position).sub x)
    let there ← characterAt b position
    let line ← sayEqual "character_second" from_ there [after] [.term here.term, .term position]
    let low ← derive (← atMost n0 position) [after]
    let high ← derive (← lessThan position (← lengthOf b)) [here.high]
    return ({ term := b, position, low, high }, [(from_, there, line)])
  | .made r isFirst =>
    let some ⟨.text .append, [a, b]⟩ ← node r | failure
    let positive (t : Nat) : M Nat := do derive (.least (← lengthOf t) 0) []
    if isFirst then
      let there ← characterAt r here.position
      let line ← sayEqual "character_first" there from_ [here.high] [.term r]
      let high ← derive (← lessThan here.position (← lengthOf r)) [here.high, ← positive b]
      return ({ here with term := r, high }, [(from_, there, line)])
    else
      let some x := tt.length a | failure
      let position ← positionOf ((← linearOf here.position).add x)
      let there ← characterAt r position
      let after ← derive (← atMost (← lengthOf a) position) [here.low]
      let line ← sayEqual "character_second" there from_ [after] [.term r, .term here.position]
      let low ← derive (← atMost n0 position) [here.low, ← positive a]
      let high ← derive (← lessThan position (← lengthOf r)) [here.high]
      return ({ term := r, position, low, high }, [(from_, there, line)])
  | .whole =>
    let some ⟨.text .substr, [s, i, _]⟩ ← node here.term | failure
    let x ← lengthOf here.term
    let filled ← derive (← lessThan n0 x) [here.low, here.high]
    let start ← say "part_start" (← atMost n0 i) [filled]
    let ending ← say "part_end" (← atMost (← mkNode .add [i, x]) (← lengthOf s)) [filled]
    let position ← positionOf ((← linearOf here.position).add (tt.linear i))
    let there ← characterAt s position
    let line ← sayEqual "character_of_part" from_ there [here.low, here.high] [.term position]
    let low ← derive (← atMost n0 position) [here.low, start]
    let high ← derive (← lessThan position (← lengthOf s)) [here.high, ending]
    return ({ term := s, position, low, high }, [(from_, there, line)])
  | .part r =>
    let some ⟨.text .substr, [s, i, _]⟩ ← node r | failure
    unless s == here.term do failure
    let position ← positionOf ((← linearOf here.position).sub (tt.linear i))
    let low ← given (← atMost n0 position)
    let high ← given (← lessThan position (← lengthOf r))
    let there ← characterAt r position
    let line ← sayEqual "character_of_part" there from_ [low, high] [.term here.position]
    return ({ term := r, position, low, high }, [(from_, there, line)])
  | .same lo hi r k =>
    let (character, first) ← inRun here lo hi
    let (there, edges) ← ofLiteral r k character
    return (there, first :: edges)
  | .encode lo hi n =>
    let (character, first) ← inRun here lo hi
    let some ⟨.text (.literal [c]), _⟩ ← node character | failure
    let some ⟨.text .toCode, [u]⟩ ← node n | failure
    let (known, line) ← ofKnownCode u c hints
    unless known == character do failure
    let (there, whole) ← single u (← sameLength u known line)
    return (there, [first, whole, (u, known, line)])
  | .decode n r k =>
    let some ⟨.text .toCode, [u]⟩ ← node n | failure
    unless u == here.term do failure
    let s ← textOf r
    let some c := s[k]? | failure
    let (known, line) ← ofKnownCode u c hints
    let length ← sameLength u known line
    let (_, whole) ← single u length
    let edges ← here.isFirst length
    let first ← characterAt u n0
    let same ← if edges.isEmpty then pure [] else pure [(from_, first, ← congruence edges from_ first)]
    let (there, last) ← ofLiteral r k known
    return (there, same ++ [whole, (u, known, line)] ++ last)
  | .codes n m =>
    let some ⟨.text .toCode, [u]⟩ ← node n | failure
    let some ⟨.text .toCode, [v]⟩ ← node m | failure
    unless u == here.term do failure
    let low ← given (← atMost n0 n)
    let n1 ← number 1
    let length ← sayEqual "code_length" (← lengthOf u) n1 [low]
    let same ← sayEqual "same_code" u v [low, ← equalNumbers n m hints]
    let (there, edges) ← single v (← sayEqual "code_length" (← lengthOf v) n1 [← derive (← atMost n0 m) (low :: hints)])
    let (_, whole) ← single u length
    let isFirst ← here.isFirst length
    let first ← characterAt u n0
    let start ← if isFirst.isEmpty then pure [] else pure [(from_, first, ← congruence isFirst from_ first)]
    return (there, start ++ [whole, (u, v, same), edges])
where
  linearOf (p : Nat) : M Linear := do
    let sum ← sumOf p
    unless sum.den == 1 do failure
    -- A string stands for its length in a sum, and not in an expression.
    let terms ← sum.sum.terms.mapM fun (t, a) => do
      if (← sortOf t) == some .string then return (← lengthOf t, a) else return (t, a)
    return { const := sum.sum.const, terms }
  /-- The first place of a string with one character, which is the whole string. -/
  single (t length : Nat) : M (Place × Nat × Nat × Nat) := do
    let n0 ← number 0
    let character ← characterAt t n0
    let n1 ← number 1
    let x ← lengthOf t
    let length ← derive (.least x 1) [length] >>= fun low => do
      return ← pin x n1 [← derive (.most x 1) [length], low]
    let line ← sayEqual "character_whole" character t [length]
    let low ← derive (← atMost n0 n0) []
    let high ← derive (← lessThan n0 x) [length]
    return ({ term := t, position := n0, low, high }, character, t, line)
  /-- A literal has one character from `lo` to `hi`. -/
  inRun (here : Place) (lo hi : Nat) : M (Nat × Nat × Nat × Nat) := do
    let s ← textOf here.term
    let some c := s[lo]? | failure
    let character ← mkNode (.text (.literal [c])) []
    let given (f : Fact) : M Nat := derive f (here.low :: here.high :: hints)
    let premises := [← given (← atMost (← number lo) here.position), ← given (← atMost here.position (← number hi))]
    let there ← characterAt here.term here.position
    let line ← sayEqual "character_in_run" there character premises [.term here.term, .term character]
    return (character, there, character, line)
  /-- A literal has a character at a position. -/
  ofLiteral (r k character : Nat) : M (Place × Edges) := do
    let position ← number k
    let there ← characterAt r position
    let (value, line) ← computed there
    unless value == character do failure
    let low ← derive (← atMost (← number 0) position) []
    let high ← derive (← lessThan position (← lengthOf r)) []
    return ({ term := r, position, low, high }, [(there, value, line)])

/-- Say a contradiction from a chain of characters. -/
def explainChain (tt : TextTables) (hints : List Nat) (c : Chain) : M Unit := do
  let n0 ← number 0
  let given (f : Fact) : M Nat := derive f hints
  -- Where it starts, and a term that the character there equals.
  let (start, origin, edges) ← match c.start with
    | .literal i k => do
      let s ← textOf i
      let some a := s[k]? | failure
      let character ← mkNode (.text (.literal [a])) []
      let (place, edges) ← explainHop.ofLiteral i k character
      pure (place, character, edges)
    | .code n => do
      let some ⟨.text .toCode, [s]⟩ ← node n | failure
      let length ← sayEqual "code_length" (← lengthOf s) (← number 1) [← given (← atMost n0 n)]
      let (place, edge) ← explainHop.single s length
      pure (place, s, [edge])
    | .difference e d => do
      let some ⟨.eq, [a, _]⟩ ← node e | failure
      let low ← say "strings_differ" (← atMost n0 d) [← need (.holds e false)]
      let high ← given (← lessThan d (← lengthOf a))
      pure ({ term := a, position := d, low, high }, ← characterAt a d, [])
  let mut here := start
  let mut edges := edges
  for hop in c.hops do
    let (next, more) ← explainHop tt hints here hop
    here := next
    edges := edges ++ more
  let last ← characterAt here.term here.position
  let hints := here.low :: here.high :: hints
  let given (f : Fact) : M Nat := derive f hints
  match c.stop with
  | .literal lo hi =>
    let s ← textOf here.term
    let (lo, hi) := (lo.getD 0, hi.getD s.length)
    let (low, high) := (← number lo, ← number hi)
    let below ← lessThan here.position low
    let above ← lessThan high here.position
    let line ← connect edges last origin
    let outside ← push (.step "character_outside" (.cover [below, above]) [line] [.number lo, .number hi])
    refute (← sayFalse "exclude" [outside, ← given below.opposite, ← given above.opposite])
  | .code m _ =>
    let some ⟨.text .toCode, [s]⟩ ← node m | failure
    let length ← equalTo (← lengthOf s) 1 hints
    let (_, whole) ← explainHop.single s length
    let isFirst ← here.isFirst length
    let first ← characterAt s n0
    let same ← if isFirst.isEmpty then pure [] else pure [(last, first, ← congruence isFirst last first)]
    let line ← connect (edges ++ same ++ [whole]) s origin
    let code ← mkNode (.text .toCode) [origin]
    let equal ← congruence [(s, origin, line)] m code
    match c.start with
    | .literal .. => contradict (equal :: (← computed code).2 :: hints)
    | _ => contradict (equal :: hints)
  | .difference =>
    let .difference e d := c.start | failure
    let some ⟨.eq, [a, b]⟩ ← node e | failure
    let (first, second) := (← characterAt a d, ← characterAt b d)
    let same ← if here.position == d then pure [] else
      let line ← equalNumbers here.position d hints
      pure [(last, second, ← congruence [(here.position, d, line)] last second)]
    let line ← connect (edges ++ same) first second
    let differ ← say "characters_differ" (.holds (← mkEq first second) false) [← need (.holds e false)]
    refute (← sayFalse "clash" [line, differ])

/-! ## Regular expressions -/

/-- An expression that matches a term, and a line that says so. -/
def explainForm (hints : List Nat) (i : Nat) : Form → M (Regex × Nat)
  | .any => matched .all "match_any" [] [.term i]
  | .literal => do
    let s ← textOf i
    let f := Fact.holds (← mkNode (.text (.member (.text s))) [i]) true
    return (.text s, ← say "evaluate" f [] [.fact f])
  | .append f g => do
    let some ⟨.text .append, [a, b]⟩ ← node i | failure
    let (r, x) ← explainForm hints a f
    let (s, y) ← explainForm hints b g
    matched (.append r s) "match_append" [x, y] []
  | .fact n value => do
    match ← node n with
    | some ⟨.text (.member r), _⟩ => signed r value (← need (.holds n value))
    | some ⟨.text .contains, [_, s]⟩ => through n s "match_containing" containing [(n, n, 0)] value
    | some ⟨.eq, [a, b]⟩ =>
      if a == i then through n b "match_equal" .text [] value
      else
        let m ← mkEq b a
        let e := Fact.holds (← mkEq n m) true
        through m a "match_equal" .text [(n, m, ← say "flip" e [] [.fact e])] value
    | _ => failure
  | .code n lo hi => do
    matched (.range lo hi) "match_code" [← bounded n lo true, ← bounded n hi false] []
  | .number n k => do
    matched (.append (.star (.range 48 48)) (.text (.ofInt k))) "match_number" [← equalTo n k hints] []
  | .equal e f => do
    let (j, line) ← equationFrom e i
    let (r, x) ← explainForm hints j f
    let (a, b) := (← mkNode (.text (.member r)) [i], ← mkNode (.text (.member r)) [j])
    return (r, ← transferLine (← congruence [(i, j, line)] a b) (.holds a true) x)
  | .part r p f => do
    let some ⟨.text .substr, [s, j, _]⟩ ← node r | failure
    unless s == i do failure
    let (e, x) ← explainForm hints r f
    let length ← lengthOf r
    let filled ← derive (← atMost (← number 1) length) hints
    match p with
    | .inside => matched (.append .all (.append e .all)) "match_inside" [x, filled] []
    | .first k =>
      let start ← if (← node j) == some (⟨.int k, []⟩ : Node) then
          let same := Fact.holds (← mkEq j j) true
          say "same_polynomial" same [] [.fact same]
        else equalTo j k hints
      matched (.append (.loop k k .char) (.append e .all)) "match_first" [x, filled, start] []
    | .last k =>
      let sum ← mkNode .add [j, ← mkNode .add [length, ← number k]]
      let ending ← equalNumbers (← lengthOf i) sum hints
      matched (.append .all (.append e (.loop k k .char))) "match_last" [x, filled, ending] []
  | .within lo hi => do
    let low ← bounded (← lengthOf i) lo true
    match hi with
    | some hi => matched (.loop lo hi .char) "match_length" [low, ← bounded (← lengthOf i) hi false] []
    | none => matched (.append (.loop lo lo .char) .all) "match_longer" [low] []
  | .both f g => do
    let (r, x) ← explainForm hints i f
    let (s, y) ← explainForm hints i g
    matched (.inter r s) "match_both" [x, y] []
where
  /-- Say by a rule that an expression matches the term. -/
  matched (r : Regex) (rule : String) (premises : List Nat) (args : List Arg) : M (Regex × Nat) := do
    return (r, ← say rule (.holds (← mkNode (.text (.member r)) [i]) true) premises args)
  /-- The same for what follows from whether an expression matches it. -/
  signed (r : Regex) (value : Bool) (line : Nat) : M (Regex × Nat) :=
    if value then return (r, line) else matched (.comp r) "match_not" [line] []
  /-- The node `n` says that the term is, or contains, the literal `s`. -/
  through (n s : Nat) (rule : String) (regex : Text → Regex) (flip : Edges) (value : Bool) : M (Regex × Nat) := do
    let u ← textOf s
    let r := regex u
    let m ← mkNode (.text (.member r)) [i]
    let line ← sayEqual rule n m [] [.term i, .term s]
    let source := match flip with
      | [(k, _, _)] => k
      | _ => n
    let edges := (n, m, line) :: flip.filter fun (a, b, _) => a != b
    signed r value (← transferLine (← connect edges m source) (.holds m value) (← need (.holds source value)))
  bounded (t n : Nat) (low : Bool) : M Nat := do
    let n ← number n
    derive (← if low then atMost n t else atMost t n) hints

/-- Say a contradiction because the term `i` has no length from `lo` to `hi`. -/
def explainLength (hints : List Nat) (i : Nat) (f : Form) (lo : Nat) (hi : Option Nat) : M Unit := do
  let (r, line) ← explainForm hints i f
  let length ← lengthOf i
  let m ← mkNode (.text (.member r)) [i]
  let bounds := (if lo == 0 then [] else [Fact.most length (lo - 1 : Int)]) ++
    (hi.map fun (h : Nat) => Fact.least length (h + 1 : Int)).toList
  let nothing ← push (.step "no_word" (.cover (.holds m false :: bounds)) []
    [.fact (.holds m true), .number lo, .number ((hi.map fun (h : Nat) => (h : Rat)).getD (-1))])
  let others ← bounds.mapM fun (b : Fact) => derive b.opposite hints
  refute (← sayFalse "exclude" (nothing :: line :: others))

/-- Say a contradiction because of an axiom about strings, and the opposites of some members of a cover. -/
def explainText (tt : TextTables) (a : TextAxiom) (members : List Fact) : M Unit := do
  let mut hints := []
  for f in members do hints := (← need f.opposite) :: hints
  match a with
  | .meaning m => explainMeaning hints m
  | .chain c => explainChain tt hints c
  | .length i f lo hi => explainLength hints i f lo hi

end Eremos.Cover.Explain
