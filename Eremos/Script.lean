import Eremos.Reader
import Eremos.Solve

/-!
# Running scripts

Executes the commands of an SMT-LIB script. **This file is trusted** to pass every
assertion that is in force to the solver, and to print the solver's answer.

A command that Eremos does not support, if it can affect an answer, makes every
later answer `unknown` until `(reset)`. A malformed one ends the script with an
error.
-/

namespace Eremos

/-- What `push` saves and `pop` restores. -/
structure Scope where
  globals : Std.TreeMap String Global
  sortNames : Std.TreeMap String Srt
  asserts : Array Nat

structure Script where
  limits : Limits := {}
  builder : Builder := {}
  asserts : Array Nat := #[]
  scopes : List Scope := []
  /-- Why the solver cannot be asked, if it cannot. -/
  blocked : Option String := none
  /-- The last answer, if nothing has changed since. -/
  last : Option Result := none

namespace Script

inductive Outcome where
  /-- Print the lines and continue. -/
  | continue (s : Script) (output : List String)
  | exit
  | error (message : String)

/-- A string literal. -/
def quoteString (s : String) : String := s!"\"{s.replace "\"" "\"\""}\""

def errorLine (message : String) : String := s!"(error {quoteString message})"

def showSort : Srt → String
  | .bool => "Bool"
  | .int => "Int"
  | .word w => s!"(_ BitVec {w})"
  | .declared id => s!"the declared sort {id}"
  | .datatype d => Sexp.quote d.name

def showVal : Val → String
  | .bool b => toString b
  | .word w x => "#b" ++ String.ofList ((List.range w).reverse.map fun k =>
    if x.getLsbD k then '1' else '0')
  | .int n => if n < 0 then s!"(- {n.natAbs})" else toString n

/-- The values of the declared constants. -/
def showModel (globals : Std.TreeMap String Global) (m : Model) : String :=
  let lines := globals.toList.filterMap fun
    | (x, .const s) =>
      (m.get x s).map fun v => s!"  (define-fun {Sexp.quote x} () {showSort s} {showVal v})"
    | _ => none
  "\n".intercalate (["("] ++ lines ++ [")"])

def checkSat (s : Script) (asserts : Array Nat) : Outcome :=
  let result := match s.blocked with
    | some reason => .unknown reason
    | none => solve (Reader.problem s.builder asserts) s.limits
  let answer := match result with
    | .sat _ => "sat"
    | .unsat => "unsat"
    | .unknown _ => "unknown"
  .continue { s with last := some result } [answer]

/-- Run something that reads declarations or terms. -/
def read (s : Script) (action : ReadM α) (next : α → Script → Outcome) : Outcome :=
  if s.blocked.isSome then .continue { s with last := none } []
  else
    -- Take the builder out of `s`, so that its arrays have one owner and are
    -- updated in place.
    let builder := s.builder
    let s := { s with builder := {}, last := none }
    match action.run builder with
    | .ok (a, builder) => next a { s with builder }
    | .error (.malformed m) => .error m
    | .error (.unsupported m) => .continue { s with blocked := some s!"unsupported: {m}" } []

def push (s : Script) (n : Nat) : Script :=
  { s with scopes := List.replicate n ⟨s.builder.globals, s.builder.sortNames, s.asserts⟩ ++ s.scopes, last := none }

def pop (s : Script) (n : Nat) : Option Script :=
  match n with
  | 0 => some { s with last := none }
  | n + 1 =>
    match s.scopes.drop n with
    | [] => none
    | scope :: scopes =>
      some { s with
        builder := { s.builder with
          globals := scope.globals, sortNames := scope.sortNames, calls := {} }
        asserts := scope.asserts, scopes, last := none }

def done (s : Script) : Outcome := .continue s []

def block (s : Script) (what : String) : Outcome :=
  .continue { s with blocked := s.blocked <|> some s!"unsupported: {what}", last := none } []

def command (s : Script) (name : String) (args : List Sexp) : Outcome :=
  match name, args with
  | "set-logic", [.symbol _] | "set-info", .keyword _ :: _ => done s
  | "set-option", [.keyword ":global-declarations", .symbol "true"] => s.block "global declarations"
  | "set-option", .keyword _ :: _ => done s
  | "declare-const", [.symbol x, srt] =>
    s.read (Reader.declare x [] srt) fun _ s => done s
  | "declare-fun", [.symbol x, .list params, srt] =>
    s.read (Reader.declare x params srt) fun _ s => done s
  | "declare-sort", [.symbol x, .numeral 0] | "declare-sort", [.symbol x] =>
    s.read (Reader.declareSort x) fun _ s => done s
  | "declare-datatype", [.symbol x, constructors] =>
    s.read (Reader.declareDatatypes [(x, constructors)]) fun _ s => done s
  | "declare-datatypes", [.list names, .list datatypes] =>
    s.read (do
      if names.isEmpty || names.length != datatypes.length then
        Reader.malformed "expected one declaration for each datatype"
      let names ← names.mapM fun
        | .list [.symbol x, .numeral 0] => return x
        | .list [.symbol _, .numeral _] => Reader.unsupported "datatypes with parameters"
        | _ => Reader.malformed "expected the name of a datatype"
      Reader.declareDatatypes (names.zip datatypes)) fun _ s => done s
  | "define-sort", [.symbol x, .list [], srt] =>
    s.read (do Reader.addSort x (← Reader.readSort srt)) fun _ s => done s
  | "define-const", [.symbol x, srt, body] | "define-fun", [.symbol x, .list [], srt, body] =>
    s.read (Reader.define x [] srt body) fun _ s => done s
  | "define-fun", [.symbol x, .list params, srt, body] =>
    s.read (Reader.define x params srt body) fun _ s => done s
  | "assert", [t] =>
    s.read (Reader.readTerm t .bool) fun a s => done { s with asserts := s.asserts.push a }
  | "check-sat", [] => s.checkSat s.asserts
  | "check-sat-assuming", [.list ts] =>
    let assertions := s.asserts
    match s.read (ts.mapM (Reader.readTerm · .bool)) fun as s =>
        s.checkSat (assertions ++ as.toArray) with
    | .continue s [] => s.checkSat s.asserts
    | outcome => outcome
  | "push", [] => done (s.push 1)
  | "push", [.numeral n] => done (s.push n)
  | "pop", [] | "pop", [.numeral _] =>
    let n := match args with
      | [.numeral n] => n
      | _ => 1
    match s.pop n with
    | some s => done s
    | none => .error "pop without a matching push"
  | "reset", [] => done { limits := s.limits }
  | "reset-assertions", [] =>
    -- Declarations are assertions too unless they are global, which is unsupported.
    done { limits := s.limits, blocked := s.blocked }
  | "echo", [.string t] => .continue s [quoteString t]
  | "exit", [] => .exit
  | "get-model", [] =>
    match s.last with
    | some (.sat m) => .continue s [showModel s.builder.globals m]
    | _ => .continue s [errorLine "there is no model"]
  | "get-info", [.keyword ":reason-unknown"] =>
    match s.last with
    | some (.unknown reason) => .continue s [s!"(:reason-unknown {quoteString reason})"]
    | _ => .continue s [errorLine "the last answer is not unknown"]
  | "get-info", [.keyword _] | "get-option", [.keyword _] | "get-value", [_]
  | "get-assertions", [] | "get-assignment", [] | "get-proof", []
  | "get-unsat-assumptions", [] | "get-unsat-core", [] => .continue s ["unsupported"]
  | "declare-sort", _ :: _ | "define-sort", _ :: _ | "define-fun-rec", _ :: _ | "define-funs-rec", _ :: _ => s.block name
  | _, _ =>
    if Sexp.reservedWords.contains name || name == "define-const" then
      .error s!"{name} has the wrong arguments"
    else s.block s!"the command {name}"

def step (s : Script) : Sexp → Outcome
  | .list (.reserved name :: args) | .list (.symbol name :: args) => s.command name args
  | _ => .error "expected a command"

/-- Run a script. `print` gets each line of output, and `explain` the reason for
each answer `unknown`. Returns whether the script has no error. -/
partial def run [Monad m] (input : ByteArray) (limits : Limits) (print explain : String → m Unit) :
    m Bool :=
  go 0 { limits }
where
  fail (pos : Nat) (message : String) : m Bool := do
    print (errorLine s!"line {Sexp.lineOf input pos}: {message}")
    return false
  go (pos : Nat) (s : Script) : m Bool := do
    match Sexp.next input pos with
    | .error e => fail e.pos e.message
    | .ok none => return true
    | .ok (some (t, next)) =>
      match s.step t with
      | .error message => fail (Sexp.skip input pos) message
      | .exit => return true
      | .continue s output =>
        for line in output do print line
        if output == ["unknown"] then
          if let some (.unknown reason) := s.last then explain reason
        go next s

/-- The output of a script. -/
def output (input : String) (limits : Limits := {}) : List String :=
  let print (line : String) : StateM (Array String) Unit := modify (·.push line)
  let (_, lines) := (run input.toUTF8 limits print fun _ => pure ()).run #[]
  lines.toList

end Script

end Eremos
