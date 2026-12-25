import Eremos.Reader

/-!
# Printing models

Prints the values of the symbols that a script declares, as definitions. A value of a
declared sort has no name in SMT-LIB, so it is printed as an abstract one, `(as @0 U)`.
If such a sort has finitely many values, a comment says how many.
-/

namespace Eremos.Printer

/-- The names that a script gives to sorts and constructors. -/
structure Names where
  sorts : Std.HashMap Nat String := {}
  constructors : Std.HashMap (Datatype × Nat) String := {}

def Names.ofBuilder (b : Builder) : Names where
  sorts := b.sortNames.foldl (init := {}) fun names x s => match s with
    | .declared id => names.insertIfNew id (Sexp.quote x)
    | _ => names
  constructors := b.globals.foldl (init := {}) fun names x g => match g with
    | .constructor d c _ => names.insert (d, c) (Sexp.quote x)
    | _ => names

variable (names : Names)

def showSort : Srt → String
  | .bool => "Bool"
  | .int => "Int"
  | .real => "Real"
  | .string => "String"
  | .word w => s!"(_ BitVec {w})"
  | .declared id => names.sorts.getD id s!"@{id}"
  | .datatype d => Sexp.quote d.name
  | .array s t => s!"(Array {showSort s} {showSort t})"

/-- A string literal. SMT-LIB writes a quote twice, and has codes for characters that ASCII does not
print, and for a backslash, so that it does not start a code. -/
def showText (s : Text) : String :=
  let digits (n : Nat) := String.ofList (Nat.toDigits 16 n)
  "\"" ++ s.foldl (fun out c => out ++
    if c = 34 then "\"\""
    else if 32 ≤ c ∧ c < 127 ∧ c ≠ 92 then String.singleton (Char.ofNat c)
    else "\\u{" ++ digits c ++ "}") "" ++ "\""

mutual

def showVal : Val → String
  | .bool b => toString b
  | .word w x => "#b" ++ String.ofList ((List.range w).reverse.map fun k =>
    if x.getLsbD k then '1' else '0')
  | .int n => if n < 0 then s!"(- {n.natAbs})" else toString n
  | .real q =>
    let size := if q.den = 1 then s!"{q.num.natAbs}.0" else s!"(/ {q.num.natAbs}.0 {q.den}.0)"
    if q < 0 then s!"(- {size})" else size
  | .text s => showText s
  | .element s n => s!"(as @{n} {showSort names (.declared s)})"
  | .built d c fields =>
    let name := names.constructors.getD (d, c) s!"@{c}"
    match fields with
    | [] => name
    | v :: vs => s!"({name} {showVal v}{showVals vs})"
  | .array s e => s!"((as const {showSort names (.array s e.srt)}) {showVal e})"
  | .updated i e r => s!"(store {showVal r} {showVal i} {showVal e})"

/-- Each value after a space. -/
def showVals : List Val → String
  | [] => ""
  | v :: vs => " " ++ showVal v ++ showVals vs

end

/-- A definition of a symbol that has these values. -/
def showTable (name : String) (params : List Srt) (result : Srt) (t : Table) : String :=
  let xs := (List.range params.length).map fun k => s!"x{k}"
  let binders := (xs.zip params).map fun (x, s) => s!"({x} {showSort names s})"
  let body := t.rows.fold (init := showVal names t.default) fun rest args v =>
    if v = t.default then rest else
    let tests := (xs.zip args).map fun (x, u) => s!"(= {x} {showVal names u})"
    let test := match tests with
      | [test] => test
      | _ => s!"(and {" ".intercalate tests})"
    s!"(ite {test} {showVal names v} {rest})"
  s!"  (define-fun {Sexp.quote name} ({" ".intercalate binders}) {showSort names result} {body})"

/-- The values of the symbols that are declared. -/
def showModel (b : Builder) (m : Model) : String :=
  let names := Names.ofBuilder b
  let sizes := (m.sizes.toList.mergeSort fun a b => a.1 ≤ b.1).map fun (s, n) =>
    s!"  ; {showSort names (.declared s)} has {n} value{if n == 1 then "" else "s"}"
  let lines := b.globals.toList.filterMap fun (x, g) =>
    let symbol : Option Symbol := match g with
      | .const s => some ⟨x, [], s⟩
      | .declared ps s => some ⟨x, ps, s⟩
      | _ => none
    symbol.bind fun f =>
      let table : Option Table := m.tables[f]? <|> f.result.default.map fun v => { default := v }
      table.map (showTable names x f.params f.result)
  "\n".intercalate (["("] ++ sizes ++ lines ++ [")"])

end Eremos.Printer
