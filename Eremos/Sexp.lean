import Init.Internal.Order.MonadTail

/-!
# S-expressions

Reads the tokens and the s-expressions of SMT-LIB, one at a time. Nesting is
bounded by memory and not by the call stack.
-/

namespace Eremos

inductive Sexp where
  /-- A symbol. `|x|` and `x` are the same one, as SMT-LIB says. -/
  | symbol (name : String)
  /-- An unquoted reserved word. `|let|` is a symbol and not a reserved word. -/
  | reserved (word : String)
  | keyword (name : String)
  | numeral (n : Nat)
  | string (s : String)
  /-- A decimal, hexadecimal or binary constant, or a token that is not UTF-8. -/
  | other (text : String)
  | list (items : List Sexp)
deriving Inhabited, BEq, Repr

namespace Sexp

-- Lets `partial_fixpoint` see tail calls after a `←`. Unlike `partial`, it gives equations, so that
-- something can be proven about these functions.
attribute [local partial_fixpoint_monotone] Lean.Order.MonadTail.monotone_bind_right

/-- The words that SMT-LIB 2.6 reserves. -/
def reservedWords : List String :=
  ["!", "_", "as", "BINARY", "DECIMAL", "exists", "HEXADECIMAL", "forall", "let", "match",
    "NUMERAL", "par", "STRING",
    "assert", "check-sat", "check-sat-assuming", "declare-const", "declare-datatype",
    "declare-datatypes", "declare-fun", "declare-sort", "define-fun", "define-fun-rec",
    "define-funs-rec", "define-sort", "echo", "exit", "get-assertions", "get-assignment",
    "get-info", "get-model", "get-option", "get-proof", "get-unsat-assumptions",
    "get-unsat-core", "get-value", "pop", "push", "reset", "reset-assertions", "set-info",
    "set-logic", "set-option"]

def isSpace (c : UInt8) : Bool := c == 32 || c == 9 || c == 10 || c == 13

def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

/-- A byte that may occur in a symbol without quotes. -/
def isSymbolByte (c : UInt8) : Bool :=
  isDigit c || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) ||
    -- ! $ % & * + - . / < = > ? @ ^ _ ~
    c == 33 || (36 ≤ c && c ≤ 38) || c == 42 || c == 43 || (45 ≤ c && c ≤ 47) ||
    (60 ≤ c && c ≤ 64) || c == 94 || c == 95 || c == 126

/-- A symbol as SMT-LIB writes it, with quotes if it needs them. -/
def quote (name : String) : String :=
  let bytes := name.toUTF8
  if !bytes.isEmpty && !isDigit (bytes.get! 0) && bytes.toList.all isSymbolByte
      && !reservedWords.contains name
  then name else s!"|{name}|"

/-- The first position from `i` on whose byte does not satisfy `p`. -/
@[specialize] def scan (b : ByteArray) (p : UInt8 → Bool) (i : Nat) : Nat :=
  if i < b.size && p (b.get! i) then scan b p (i + 1) else i
partial_fixpoint

/-- Skip white space and comments. -/
def skip (b : ByteArray) (i : Nat) : Nat :=
  let i := scan b isSpace i
  if i < b.size && b.get! i == 59 then skip b (scan b (fun c => c != 10 && c != 13) i) else i
partial_fixpoint

/-- The line of a position, counted from 1. -/
def lineOf (b : ByteArray) (pos : Nat) : Nat :=
  (b.extract 0 pos).foldl (fun n c => if c == 10 then n + 1 else n) 1

/-- What is wrong, and where. -/
structure Error where
  pos : Nat
  message : String

/-- The end of a string literal whose contents start at `i`. Two quotes in a row
stand for one. -/
def scanString (b : ByteArray) (i : Nat) : Nat :=
  let i := scan b (· != 34) i
  if i + 1 < b.size && b.get! (i + 1) == 34 then scanString b (i + 2) else i
partial_fixpoint

/-- Read the atom at `i`, where there is a byte that is not white space. -/
def atom (b : ByteArray) (i : Nat) : Except Error (Sexp × Nat) := do
  let text (i j : Nat) (f : String → Sexp) : Sexp :=
    match String.fromUTF8? (b.extract i j) with
    | some s => f s
    | none => .other "a token that is not UTF-8"
  let c := b.get! i
  if c == 124 then
    let j := scan b (· != 124) (i + 1)
    if j ≥ b.size then throw ⟨i, "a quoted symbol does not end"⟩
    if (b.extract (i + 1) j).toList.contains 92 then throw ⟨i, "a quoted symbol contains \\"⟩
    return (text (i + 1) j .symbol, j + 1)
  if c == 34 then
    let j := scanString b (i + 1)
    if j ≥ b.size then throw ⟨i, "a string does not end"⟩
    return (text (i + 1) j fun s => .string (s.replace "\"\"" "\""), j + 1)
  if c == 58 then
    let j := scan b isSymbolByte (i + 1)
    if j == i + 1 then throw ⟨i, "a keyword has no name"⟩
    return (text i j .keyword, j)
  if c == 35 then
    let j := scan b isSymbolByte (i + 1)
    if j ≤ i + 2 || (b.get! (i + 1) != 120 && b.get! (i + 1) != 98) then
      throw ⟨i, "# does not start a constant"⟩
    return (text i j .other, j)
  if !isSymbolByte c then throw ⟨i, s!"unexpected byte {c}"⟩
  let j := scan b isSymbolByte i
  if !isDigit c then
    return (text i j fun s => if reservedWords.contains s then .reserved s else .symbol s, j)
  -- A numeral or a decimal.
  let k := scan b isDigit i
  if c == 48 && k > i + 1 then throw ⟨i, "a numeral starts with 0"⟩
  if k == j then
    return (text i j fun s => .numeral (s.toNat?.getD 0), j)
  if b.get! k == 46 && k + 1 < j && scan b isDigit (k + 1) == j then return (text i j .other, j)
  throw ⟨i, "a symbol starts with a digit"⟩

/-- Read the s-expression at or after `i`. Returns it with the position after it,
or `none` at the end of the input. -/
def next (b : ByteArray) (i : Nat) : Except Error (Option (Sexp × Nat)) :=
  go i []
where
  /-- `stack` has the lists being read, innermost first, each with its position and
  its items in reverse. -/
  go (i : Nat) (stack : List (Nat × List Sexp)) : Except Error (Option (Sexp × Nat)) := do
    let i := skip b i
    if i ≥ b.size then
      match stack with
      | [] => return none
      | (start, _) :: _ => throw ⟨start, "a parenthesis is not closed"⟩
    if b.get! i == 40 then go (i + 1) ((i, []) :: stack)
    else if b.get! i == 41 then
      match stack with
      | [] => throw ⟨i, "unexpected )"⟩
      | [(_, items)] => return some (.list items.reverse, i + 1)
      | (_, items) :: (start, outer) :: stack =>
        go (i + 1) ((start, .list items.reverse :: outer) :: stack)
    else
      let (item, j) ← atom b i
      match stack with
      | [] => return some (item, j)
      | (start, items) :: stack => go j ((start, item :: items) :: stack)
  partial_fixpoint

end Sexp

end Eremos
