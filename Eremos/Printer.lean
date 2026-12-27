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
  | .set s => s!"(Set {showSort s})"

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
  | .set a => showElements a

/-- A set, given as an array. -/
def showElements : Val → String
  | .updated i _ (.array _ _) => s!"(set.singleton {showVal i})"
  | .updated i _ r => s!"(set.union (set.singleton {showVal i}) {showElements r})"
  | .array s _ => s!"(as set.empty {showSort names (.set s)})"
  | _ => "@set"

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

/-- A definition of a constant that is a root of a polynomial. -/
def showRoot (r : ModelRoot) : String :=
  let number (q : Rat) := showVal {} (.real q)
  let x := Sexp.quote r.name
  let isUsed (y : String) : Bool := r.polynomial.any (·.1.contains y) || r.name == y
  -- One of the first names is free, because there are more of them than names in the polynomial.
  let names := (List.range (1 + r.polynomial.foldl (fun n (m, _) => n + m.length) 1)).map fun i =>
    if i == 0 then "root" else s!"root_{i}"
  let bound := (names.find? (!isUsed ·)).getD "root"
  let summand (m : List String) (a : Int) : String :=
    let factors := m.map fun y => if y == r.name then bound else Sexp.quote y
    match (if a == 1 && !m.isEmpty then factors else number a :: factors) with
    | [one] => one
    | all => s!"(* {" ".intercalate all})"
  let sum := match r.polynomial.map fun (m, a) => summand m a with
    | [one] => one
    | all => s!"(+ {" ".intercalate all})"
  s!"  (define-fun {x} () Real (witness (({bound} Real)) \
    (and (<= {number r.lower} {bound} {number r.upper}) (= {sum} 0.0))))"

/-- The values of the symbols that are declared. -/
def showModel (b : Builder) (m : Model) : String :=
  let names := Names.ofBuilder b
  let sizes := (m.sizes.toList.mergeSort fun a b => a.1 ≤ b.1).map fun (s, n) =>
    s!"  ; {showSort names (.declared s)} has {n} value{if n == 1 then "" else "s"}"
  let isRoot (x : String) : Bool := m.roots.any (·.name == x)
  let lines := (b.globals.toList.filter fun (x, g) => !(g matches .const .real) || !isRoot x).filterMap fun (x, g) =>
    let symbol : Option Symbol := match g with
      | .const s => some ⟨x, [], s⟩
      | .declared ps s => some ⟨x, ps, s⟩
      | _ => none
    symbol.bind fun f =>
      let table : Option Table := m.tables[f]? <|> f.result.default.map fun v => { default := v }
      table.map (showTable names x f.params f.result)
  let roots := m.roots.filter fun r => b.globals.toList.any fun (x, g) => x == r.name && g matches .const .real
  "\n".intercalate (["("] ++ sizes ++ lines ++ roots.map showRoot ++ [")"])

end Eremos.Printer
