import Std.Data.HashMap
import Std.Data.TreeMap
import Eremos.Problem
import Eremos.Sexp

/-!
# Reading terms

Turns s-expressions into nodes. Equal nodes are stored once, and a `let` binds a
name to a node, so sharing in the input is kept.

**This file is trusted.** The theorems say that Eremos answers correctly for the
`Problem` it is given. That this is the problem in the input is up to the code
below, which is tested and not proven.

Operators that `Node` does not have are expressed through the ones it has:
`a < b` becomes `¬ (b ≤ a)`, for example. An operator or a sort that Eremos does
not know is `Failure.unsupported`, which leads to the answer `unknown`.
-/

namespace Eremos

inductive Failure where
  /-- The input is not SMT-LIB. -/
  | malformed (message : String)
  /-- The input may be SMT-LIB, but Eremos does not handle it. -/
  | unsupported (message : String)

/-- What a name means outside of any `let`. -/
inductive Global where
  | const (srt : Srt)
  /-- A defined constant or a term with a `:named` attribute. -/
  | term (node : Nat)
  | function (params : List (String × Srt)) (result : Srt) (body : Sexp)

/-- What the names bound by `let`, or the parameters of a definition, stand for. -/
abbrev Locals := Std.TreeMap String Nat

structure Builder where
  nodes : Array Node := #[]
  sorts : Array Srt := #[]
  /-- The index of every node. -/
  index : Std.HashMap Node Nat := {}
  globals : Std.TreeMap String Global := {}
  /-- The results of applying defined functions, so that none is computed twice.
  Valid for the current `globals`. -/
  calls : Std.HashMap (String × List Nat) Nat := {}

abbrev ReadM := StateT Builder (Except Failure)

namespace Reader

def malformed (message : String) : ReadM α := throw (.malformed message)
def unsupported (message : String) : ReadM α := throw (.unsupported message)

/-! ## Building nodes -/

/-- The index of a node, which is added if it is new. `op` names the operator in
an error message. -/
def mk (n : Node) (op : String) : ReadM Nat := do
  let b ← get
  if let some i := b.index[n]? then return i
  match n.sort (b.sorts[·]?) with
  | none => malformed s!"the arguments of {op} have the wrong sorts"
  | some s =>
    modifyGet fun b =>
      let i := b.nodes.size
      (i, { b with nodes := b.nodes.push n, sorts := b.sorts.push s, index := b.index.insert n i })

def mkInt (n : Int) : ReadM Nat := mk (.int n) "a numeral"
def mkNot (a : Nat) (op : String) : ReadM Nat := mk (.not a) op

/-- SMT-LIB has no negative literals, so `(- 5)` is read as one. -/
def mkNeg (a : Nat) : ReadM Nat := do
  if let some (.int n) := (← get).nodes[a]? then mkInt (-n)
  else mk (.mul (← mkInt (-1)) a) "-"

def mkSub (a b : Nat) : ReadM Nat := do mk (.add a (← mkNeg b)) "-"

def mkLt (a b : Nat) (op : String) : ReadM Nat := do mkNot (← mk (.le b a) op) op

/-- `div` and `mod` by a literal other than `0`. Division by `0` has whatever
value the model gives it, and `Node` has no operator for that. -/
def mkDivMod (node : Nat → Int → Node) (op : String) (a b : Nat) : ReadM Nat := do
  match (← get).nodes[b]? with
  | some (.int k) =>
    if k = 0 then unsupported s!"{op} by 0" else mk (node a k) op
  | _ => unsupported s!"{op} by a term that is not a literal"

/-- Combine terms from the left: `f (f a b) c`. -/
def leftAssoc (f : Nat → Nat → ReadM Nat) : List Nat → ReadM Nat
  | [] => malformed "an operator has no arguments"
  | a :: as => as.foldlM f a

def conjunction (as : List Nat) : ReadM Nat :=
  if as.isEmpty then mk (.bool true) "true" else leftAssoc (fun a b => mk (.and a b) "and") as

/-- `f a b ∧ f b c ∧ …` -/
def chain (f : Nat → Nat → ReadM Nat) (as : List Nat) : ReadM Nat := do
  conjunction (← (as.zip as.tail).mapM fun (a, b) => f a b)

def mkDistinct (as : List Nat) : ReadM Nat := do
  let rec go : List Nat → ReadM (List Nat)
    | [] => return []
    | a :: as => do
      let here ← as.mapM fun b => do mkNot (← mk (.eq a b) "distinct") "distinct"
      return here ++ (← go as)
  conjunction (← go as)

/-- The operators, each with the least and the greatest number of arguments. -/
def operators : List (String × Nat × Option Nat) :=
  [("not", 1, some 1), ("=>", 2, none), ("and", 1, none), ("or", 1, none), ("xor", 2, none),
    ("=", 2, none), ("distinct", 2, none), ("ite", 3, some 3), ("+", 2, none), ("-", 1, none),
    ("*", 2, none), ("div", 2, none), ("mod", 2, some 2), ("abs", 1, some 1), ("<=", 2, none),
    ("<", 2, none), (">=", 2, none), (">", 2, none)]

/-- Names that belong to SMT-LIB's theories and cannot be declared. -/
def isTheorySymbol (s : String) : Bool :=
  s == "true" || s == "false" || operators.any (·.1 == s)

/-- Apply an operator to a number of arguments that `operators` allows. -/
def applyOperator (op : String) (args : List Nat) : ReadM Nat :=
  match op, args with
  | "not", [a] => mkNot a op
  | "=>", as =>
    match as.reverse with
    | [] => malformed "=> has no arguments"
    | last :: init => init.foldlM (fun r a => do mk (.or (← mkNot a op) r) op) last
  | "and", [a] => mk (.and a a) op
  | "and", as => leftAssoc (fun a b => mk (.and a b) op) as
  | "or", [a] => mk (.or a a) op
  | "or", as => leftAssoc (fun a b => mk (.or a b) op) as
  | "xor", as => leftAssoc (fun a b => do
      -- The sorts must be `Bool`, which `=` does not check.
      let _ ← mk (.and a b) op
      mkNot (← mk (.eq a b) op) op) as
  | "=", as => chain (fun a b => mk (.eq a b) op) as
  | "distinct", as => mkDistinct as
  | "ite", [c, a, b] => mk (.ite c a b) op
  | "+", as => leftAssoc (fun a b => mk (.add a b) op) as
  | "-", [a] => mkNeg a
  | "-", as => leftAssoc mkSub as
  | "*", as => leftAssoc (fun a b => mk (.mul a b) op) as
  | "div", as => leftAssoc (mkDivMod .div op) as
  | "mod", [a, b] => mkDivMod .mod op a b
  | "abs", [a] => do
    let positive ← mk (.le (← mkInt 0) a) op
    mk (.ite positive a (← mkNeg a)) op
  | "<=", as => chain (fun a b => mk (.le a b) op) as
  | "<", as => chain (fun a b => mkLt a b op) as
  | ">=", as => chain (fun a b => mk (.le b a) op) as
  | ">", as => chain (fun a b => mkLt b a op) as
  | _, _ => malformed s!"wrong number of arguments for {op}"

/-! ## Reading terms -/

def readSort : Sexp → ReadM Srt
  | .symbol "Bool" => return .bool
  | .symbol "Int" => return .int
  | .symbol s => unsupported s!"the sort {s}"
  | .list (_ :: _) => unsupported "a sort with arguments"
  | _ => malformed "expected a sort"

/-- What is left to do while reading a term. Finished terms wait on a separate
stack, so the depth of a term is bounded by memory only. -/
inductive Task where
  | read (t : Sexp) (locals : Locals)
  | operator (op : String) (arity : Nat)
  | divisible (n : Nat)
  | call (f : String) (params : List (String × Srt)) (result : Srt) (body : Sexp)
  /-- Check the sort of a call's result and remember it. -/
  | return (f : String) (args : List Nat) (result : Srt)
  | bind (names : List String) (body : Sexp) (locals : Locals)
  | name (s : String)

/-- Whether a name can be declared, defined or used for a `:named` term. -/
def checkFresh (s : String) : ReadM Unit := do
  if isTheorySymbol s then malformed s!"{Sexp.quote s} is a symbol of the theory"
  if (← get).globals.contains s then malformed s!"{Sexp.quote s} is already declared"

def addGlobal (s : String) (g : Global) : ReadM Unit :=
  modify fun b => { b with globals := b.globals.insert s g }

/-- The name given by the attributes of a term, if any. -/
def readAttributes : List Sexp → ReadM (Option String)
  | [] => return none
  | .keyword ":named" :: .symbol s :: rest => do
    if (← readAttributes rest).isSome then malformed "a term has two names"
    return some s
  | .keyword ":named" :: _ => malformed ":named needs a symbol"
  | .keyword _ :: .keyword k :: rest => readAttributes (.keyword k :: rest)
  | .keyword _ :: _ :: rest => readAttributes rest
  | [.keyword _] => return none
  | _ => malformed "expected an attribute"

/-- The bindings of a `let`. -/
def readBindings (bindings : List Sexp) : ReadM (List (String × Sexp)) := do
  let bindings ← bindings.mapM fun
    | .list [.symbol x, t] => return (x, t)
    | _ => malformed "expected a binding in let"
  if bindings.isEmpty then malformed "a let binds nothing"
  checkDuplicates (bindings.map (·.1))
  return bindings
where
  checkDuplicates (names : List String) : ReadM Unit := do
    let mut seen : Std.TreeSet String := {}
    for x in names do
      if seen.contains x then malformed s!"{Sexp.quote x} is bound twice"
      seen := seen.insert x

/-- The tasks that read one term. -/
def start (t : Sexp) (locals : Locals) : ReadM (Sum Nat (List Task)) := do
  let apply (args : List Sexp) (task : Task) : ReadM (Sum Nat (List Task)) :=
    return .inr (args.map (.read · locals) ++ [task])
  match t with
  | .numeral n => return .inl (← mkInt n)
  | .symbol s =>
    if let some i := locals[s]? then return .inl i
    match (← get).globals[s]? with
    | some (.const srt) => return .inl (← mk (.const srt s) s)
    | some (.term i) => return .inl i
    | some (.function ..) => malformed s!"{Sexp.quote s} needs arguments"
    | none =>
      if s == "true" then return .inl (← mk (.bool true) s)
      if s == "false" then return .inl (← mk (.bool false) s)
      if isTheorySymbol s then malformed s!"{s} needs arguments"
      unsupported s!"{Sexp.quote s} is not declared, or not known to Eremos"
  | .string _ => unsupported "strings"
  | .other text => unsupported s!"the constant {text}"
  | .reserved w => malformed s!"unexpected {w}"
  | .keyword k => malformed s!"unexpected {k}"
  | .list [.reserved "let", .list bindings, body] =>
    let bindings ← readBindings bindings
    apply (bindings.map (·.2)) (.bind (bindings.map (·.1)) body locals)
  | .list (.reserved "!" :: t :: attributes) =>
    if attributes.isEmpty then malformed "! without attributes"
    match ← readAttributes attributes with
    | none => return .inr [.read t locals]
    | some s =>
      unless locals.isEmpty do unsupported ":named inside let or a definition"
      return .inr [.read t locals, .name s]
  | .list (.reserved w :: _) =>
    if w == "forall" || w == "exists" then unsupported "quantifiers"
    if w == "_" || w == "as" || w == "match" then unsupported s!"a term that starts with {w}"
    malformed s!"unexpected {w}"
  | .list [.list [.reserved "_", .symbol "divisible", .numeral n], a] =>
    if n = 0 then malformed "divisible by 0"
    apply [a] (.divisible n)
  | .list (.list (.reserved w :: _) :: _) =>
    if w == "_" || w == "as" then unsupported s!"a function that starts with {w}"
    malformed s!"unexpected {w}"
  | .list (.symbol f :: args) =>
    if args.isEmpty then malformed s!"{Sexp.quote f} is applied to nothing"
    if locals.contains f then malformed s!"{Sexp.quote f} is not a function"
    match (← get).globals[f]? with
    | some (.function params result body) =>
      if args.length ≠ params.length then
        malformed s!"wrong number of arguments for {Sexp.quote f}"
      apply args (.call f params result body)
    | some _ => malformed s!"{Sexp.quote f} is not a function"
    | none =>
      match operators.find? (·.1 == f) with
      | none => unsupported s!"{Sexp.quote f} is not declared, or not known to Eremos"
      | some (_, least, greatest) =>
        if args.length < least || greatest.any (args.length > ·) then
          malformed s!"wrong number of arguments for {f}"
        apply args (.operator f args.length)
  | .list _ => malformed "expected a term"

/-- Take the results for `n` arguments, which are in reverse. -/
def popArgs (n : Nat) (done : List Nat) : List Nat × List Nat :=
  ((done.take n).reverse, done.drop n)

/-- Do the tasks. `done` has the terms that are read, the last one first. -/
partial def run : List Task → (done : List Nat) → ReadM Nat
  | [], [i] => return i
  | [], _ => malformed "expected a term"
  | .read t locals :: tasks, done => do
    match ← start t locals with
    | .inl i => run tasks (i :: done)
    | .inr new => run (new ++ tasks) done
  | .operator op arity :: tasks, done => do
    let (args, done) := popArgs arity done
    run tasks ((← applyOperator op args) :: done)
  | .divisible n :: tasks, done => do
    let (args, done) := popArgs 1 done
    let r ← leftAssoc (mkDivMod .mod "divisible") (args ++ [← mkInt n])
    run tasks ((← mk (.eq r (← mkInt 0)) "divisible") :: done)
  | .call f params result body :: tasks, done => do
    let (args, done) := popArgs params.length done
    let b ← get
    for (_, srt) in params, a in args do
      if b.sorts[a]? != some srt then
        malformed s!"the arguments of {Sexp.quote f} have the wrong sorts"
    if let some i := b.calls[(f, args)]? then run tasks (i :: done)
    else
      let locals := .ofList ((params.map (·.1)).zip args)
      run (.read body locals :: .return f args result :: tasks) done
  | .return f args result :: tasks, done => do
    if let i :: _ := done then
      if (← get).sorts[i]? != some result then
        malformed s!"the definition of {Sexp.quote f} has the wrong sort"
      modify fun b => { b with calls := b.calls.insert (f, args) i }
    run tasks done
  | .bind names body locals :: tasks, done => do
    let (values, done) := popArgs names.length done
    let locals := (names.zip values).foldl (fun l (x, i) => l.insert x i) locals
    run (.read body locals :: tasks) done
  | .name s :: tasks, done => do
    checkFresh s
    if let i :: _ := done then addGlobal s (.term i)
    run tasks done

/-- Read a term of the given sort. -/
def readTerm (t : Sexp) (srt : Srt) : ReadM Nat := do
  let i ← run [.read t {}] []
  if (← get).sorts[i]? != some srt then malformed "a term has the wrong sort"
  return i

/-! ## Declarations -/

def declare (s : String) (srt : Sexp) : ReadM Unit := do
  checkFresh s
  addGlobal s (.const (← readSort srt))

def define (s : String) (params : List Sexp) (srt body : Sexp) : ReadM Unit := do
  checkFresh s
  let result ← readSort srt
  if params.isEmpty then addGlobal s (.term (← readTerm body result))
  else
    let params ← params.mapM fun
      | .list [.symbol x, srt] => return (x, ← readSort srt)
      | _ => malformed "expected a parameter"
    readBindings.checkDuplicates (params.map (·.1))
    addGlobal s (.function params result body)

/-! ## The problem -/

/-- The problem with the given assertions, which contains only the nodes that they
refer to. -/
def problem (b : Builder) (asserts : Array Nat) : Problem := Id.run do
  let mut used := Array.replicate b.nodes.size false
  for a in asserts do used := used.setIfInBounds a true
  used := Nat.foldRev b.nodes.size (init := used) fun i _ used =>
    if used.getD i false then b.nodes[i].children.foldl (·.setIfInBounds · true) used else used
  let mut renamed := Array.replicate b.nodes.size 0
  let mut nodes := #[]
  for i in [0:b.nodes.size] do
    if used.getD i false then
      renamed := renamed.setIfInBounds i nodes.size
      nodes := nodes.push (rename (renamed.getD · 0) (b.nodes.getD i default))
  return { nodes, asserts := asserts.map (renamed.getD · 0) }
where
  rename (f : Nat → Nat) : Node → Node
    | .const s x => .const s x
    | .bool b => .bool b
    | .int n => .int n
    | .not a => .not (f a)
    | .and a b => .and (f a) (f b)
    | .or a b => .or (f a) (f b)
    | .eq a b => .eq (f a) (f b)
    | .ite c a b => .ite (f c) (f a) (f b)
    | .add a b => .add (f a) (f b)
    | .mul a b => .mul (f a) (f b)
    | .le a b => .le (f a) (f b)
    | .div a k => .div (f a) k
    | .mod a k => .mod (f a) k

end Reader

end Eremos
