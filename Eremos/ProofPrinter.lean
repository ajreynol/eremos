import Eremos.Proof
import Eremos.Script
import Eremos.Statistics

/-!
# Printing proofs

Writes a `Proof` in the syntax of Eunoia, so that Ethos can check it with the rules in `proofs/eo/` and
compare its assumptions with the script. [`proofs/eo/README.md`](../proofs/eo/README.md) says how.

An assertion appears twice: as it is in the script, and as what the reader made of it. The rule `read`
says that these mean the same. The first form comes from the script and not from the reader, so a mistake
in the reader cannot hide in a proof.

A term that occurs more than once gets a name: `@t5` is node 5 of the problem, and `@r5` a part of an
assertion. Nothing here is trusted.
-/

namespace Eremos.ProofPrinter

open Proof (Fact Says Arg Line Gate Wires)

/-! ## The script -/

/-- What comes before the answer in a script. -/
structure Source where
  builder : Builder
  /-- The assertions in the order of the problem's, as the script has them and as nodes. -/
  assertions : Array (Sexp × Nat) := #[]
  /-- The definitions, by name: parameters with their sorts, and the body. -/
  definitions : Std.HashMap String (List Sexp × Sexp) := {}

/-- The terms in a term that have a name, each with its name. -/
partial def namesIn (t : Sexp) : List (String × Sexp) :=
  match t with
  | .list (.reserved "!" :: t :: attributes) =>
    let rec find : List Sexp → List (String × Sexp)
      | .keyword ":named" :: .symbol x :: rest => (x, t) :: find rest
      | _ :: rest => find rest
      | [] => []
    namesIn t ++ find attributes
  | .list ts => ts.flatMap namesIn
  | _ => []

/-- Read a script up to a question, which comes after `question` others. This has to do with the builder what
running the script does, because a proof refers to its nodes by number. -/
partial def Source.read (input : ByteArray) (question : Nat := 0) : Except String Source :=
  go question 0 {} { builder := {} } []
where
  /-- `outer` has the definitions from before each `push` that is in force. -/
  go (left pos : Nat) (s : Script) (source : Source) (outer : List (Std.HashMap String (List Sexp × Sexp))) :
      Except String Source := do
    match Sexp.next input pos with
    | .error e => throw e.message
    | .ok none => throw "the script does not ask this"
    | .ok (some (t, next)) =>
      let source := match t with
        | .list [.reserved "define-fun", .symbol f, .list ps, _, body] =>
          { source with definitions := source.definitions.insert f (ps, body) }
        | .list [.reserved "define-const", .symbol f, _, body] =>
          { source with definitions := source.definitions.insert f ([], body) }
        | _ => source
      let source := { source with
        definitions := (namesIn t).foldl (fun all (x, t) => all.insert x ([], t)) source.definitions }
      let ask (extra : List Sexp) : Except String Source := do
        if left != 0 then
          match s.read (extra.mapM (Reader.readTerm · .bool)) fun _ s => s.done with
          | .continue s _ => go (left - 1) next s source outer
          | _ => throw "an assumption that cannot be read"
        else if s.blocked.isSome then throw "the script has something that is not supported"
        else match (extra.mapM (Reader.readTerm · .bool)).run s.builder with
          | .ok (nodes, builder) =>
            return { source with builder, assertions := source.assertions ++ (extra.zip nodes).toArray }
          | .error _ => throw "an assumption that cannot be read"
      match t with
      | .list [.reserved "check-sat"] => ask []
      | .list [.reserved "check-sat-assuming", .list ts] => ask ts
      | _ => match s.step t with
        | .error m => throw m
        | .exit | .answer .. => throw "the script does not ask this"
        | .continue s _ => match t with
          | .list [.reserved "assert", t] =>
            let source := match s.asserts.back? with
              | some a => { source with assertions := source.assertions.push (t, a) }
              | none => source
            go left next s source outer
          | .list (.reserved "reset" :: _) | .list (.reserved "reset-assertions" :: _) =>
            go left next s { builder := {} } []
          | _ =>
            -- After `push` there are more scopes, and after `pop` fewer.
            let depth := s.scopes.length
            if outer.length < depth then
              go left next s source (List.replicate (depth - outer.length) source.definitions ++ outer)
            else match outer.drop (outer.length - depth - 1) with
              | definitions :: rest =>
                if depth == outer.length then go left next s source outer
                else go left next s { source with definitions, assertions := source.assertions.take s.asserts.size } rest
              | [] => go left next s source outer

/-! ## Names and literals -/

structure Names extends Printer.Names where
  selectors : Std.HashMap (Datatype × Nat × Nat) String := {}

def Names.ofBuilder (b : Builder) : Names where
  toNames := .ofBuilder b
  selectors := b.globals.foldl (init := {}) fun names x g => match g with
    | .selector d c k => names.insert (d, c, k) (Sexp.quote x)
    | _ => names

/-- A rational number. Ethos has literals for these. -/
def showReal (q : Rat) : String := s!"{q.num}/{q.den}"

/-- A weight, which can be a numeral. -/
def showNumber (q : Rat) : String := if q.den == 1 then toString q.num else showReal q

def showWord (w n : Nat) : String :=
  "#b" ++ String.ofList ((List.range w).reverse.map fun k => if n.testBit k then '1' else '0')

def app (f : String) (args : List String) : String :=
  if args.isEmpty then f else s!"({f} {" ".intercalate args})"

def showList (all : List String) : String := if all.isEmpty then "@list.nil" else app "@list" all

/-- A regular expression. -/
def showRegex : Regex → String
  | .none => "re.none"
  | .text s => app "str.to_re" [Printer.showText s]
  | .range lo hi =>
    if lo == 0 && hi == Text.maxChar then "re.allchar"
    else app "re.range" [Printer.showText [lo], Printer.showText [hi]]
  | .append r s => app "re.++" [showRegex r, showRegex s]
  | .union r s => app "re.union" [showRegex r, showRegex s]
  | .inter r s => app "re.inter" [showRegex r, showRegex s]
  | .star r => app "re.*" [showRegex r]
  | .comp r => app "re.comp" [showRegex r]
  | .loop lo hi r => app "re.loop" [toString lo, toString hi, showRegex r]

def showTextOp (f : TextOp) (args : List String) : String :=
  let word (f : String) := app f args
  let withRegex (f : String) (r : Regex) := app f (args.take 1 ++ [showRegex r] ++ args.drop 1)
  match f with
  | .literal s => Printer.showText s
  | .length => word "str.len"
  | .append => word "str.++"
  | .substr => word "str.substr"
  | .contains => word "str.contains"
  | .indexOf => word "str.indexof"
  | .replace => word "str.replace"
  | .replaceAll => word "str.replace_all"
  | .toCode => word "str.to_code"
  | .ofCode => word "str.from_code"
  | .toInt => word "str.to_int"
  | .ofInt => word "str.from_int"
  | .less => word "str.<"
  | .member r => withRegex "str.in_re" r
  | .indexIn r => withRegex "str.indexof_re" r
  | .replaceIn r => withRegex "str.replace_re" r
  | .replaceAllIn r => withRegex "str.replace_re_all" r
  | .same r s => app "=" [showRegex r, showRegex s]
  | .difference => word "@strings_deq_diff"

/-! ## Assertions as they are in the script -/

structure Raw where
  /-- Definitions of names for terms. -/
  lines : Array String := #[]
  /-- The names of the variables that are bound, by how they are written. -/
  variables : Std.HashMap String String := {}
  /-- Results of calls to defined functions. -/
  calls : Std.HashMap (String × List String) (String × Bool) := {}
  /-- Whether the assertion has an operator that the rule `read` does not know. -/
  strange : Bool := false

abbrev RawM := StateT Raw (Except String)

/-- The operators for which the program `$read` of the signature computes what the reader makes of them. -/
def readOperators : List String :=
  ["not", "=>", "and", "or", "xor", "=", "distinct", "ite", "+", "-", "*", "div", "mod", "abs", "/", "to_real",
    "to_int", "is_int", "<=", "<", ">=", ">", "select", "store", "set.singleton", "set.member", "set.subset",
    "set.insert", "concat", "bvnot", "bvneg", "bvand", "bvor", "bvxor", "bvadd", "bvmul", "bvnand", "bvnor", "bvxnor",
    "bvcomp", "bvsub", "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod", "bvshl", "bvlshr", "bvashr", "bvult", "bvule",
    "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge", "ubv_to_int", "sbv_to_int", "set.is_empty",
    "set.is_singleton", "str.++", "str.len", "str.at", "str.substr", "str.prefixof", "str.suffixof", "str.contains",
    "str.indexof", "str.replace", "str.replace_all", "str.is_digit", "str.to_code", "str.from_code", "str.to_int",
    "str.from_int", "str.<", "str.<=", "str.in_re", "str.to_re", "re.++", "re.union", "re.inter", "re.diff", "re.*",
    "re.+", "re.opt", "re.comp", "re.range"]

/-- The same for operators with indices. -/
def readIndexed : List String :=
  ["is", "divisible", "extract", "zero_extend", "sign_extend", "repeat", "rotate_left", "rotate_right", "int_to_bv",
    "int2bv", "re.^", "re.loop"]

/-- Operators that the reader does not change. -/
def keptOperators : List String := ["set.union", "set.inter", "set.minus"]

/-- The names of values that the reader does not change. -/
def keptConstants : List String := ["true", "false", "re.none", "re.all", "re.allchar"]

/-- Whether a term is a regular expression, by how it starts. -/
def isRegex (lines : Array String) (text : String) : Bool :=
  let starts (text : String) : Bool :=
    ["re.", "(re.", "(str.to_re "].any fun (start : String) => text.startsWith start
  let line : Option String := (text.dropPrefix? "@r").bind fun k => k.toNat?.bind (lines[·]?)
  -- The definition of the name `@r5` is the line `(define @r5 () …)`.
  match line with
  | some line => starts (line.drop (s!"(define {text} () ".length)).toString
  | none => starts text

/-- Give a term a name, unless it is short. -/
def nameTerm (text : String) : RawM String := do
  if !text.startsWith "(" then return text
  modifyGet fun s =>
    let name := s!"@r{s.lines.size}"
    (name, { s with lines := s.lines.push s!"(define {name} () {text})" })

partial def raw (source : Source) (names : Names) (locals : Std.HashMap String String) (t : Sexp) :
    RawM String := do
  let again := raw source names locals
  let strange : RawM Unit := modify fun s => { s with strange := true }
  let showSort (t : Sexp) : RawM String := do
    match (Reader.readSort t).run source.builder with
    | .ok (srt, _) => return Printer.showSort names.toNames srt
    | .error _ => throw "a sort that cannot be read"
  let call (f : String) (args : List String) : RawM String := do
    let some (params, body) := source.definitions[f]? | throw s!"{f} has no definition"
    if let some (text, isStrange) := (← get).calls[(f, args)]? then
      if isStrange then strange
      return text
    let before := (← get).strange
    modify fun s => { s with strange := false }
    let params := params.map fun
      | .list (.symbol x :: _) => x
      | _ => ""
    let text ← nameTerm (← raw source names (.ofList (params.zip args)) body)
    modify fun s => { s with calls := s.calls.insert (f, args) (text, s.strange), strange := s.strange || before }
    return text
  match t with
  | .numeral n => return if source.builder.realNumerals then showReal n else toString n
  | .string s =>
    -- Ethos wants characters such as a tab as escape sequences.
    let written (c : Char) : String :=
      if c == '"' then "\"\"" else if c.toNat < 32 then "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"
      else c.toString
    return "\"" ++ String.join (s.toList.map written) ++ "\""
  | .other text => return text
  | .symbol s =>
    if let some text := locals[s]? then return text
    match source.builder.globals[s]? with
    | some (.term _) | some (.regex _) => call s []
    | none =>
      unless keptConstants.contains s do strange
      return s
    | _ => return Sexp.quote s
  | .list [.reserved "let", .list bindings, body] =>
    let mut inner := locals
    for b in bindings do
      if let .list [.symbol x, value] := b then
        inner := inner.insert x (← nameTerm (← again value))
    raw source names inner body
  | .list (.reserved "!" :: t :: _) => again t
  | .list [.reserved q, .list xs, body] =>
    let mut inner := locals
    let mut all := []
    for x in xs do
      let .list [.symbol x, srt] := x | throw "a variable that cannot be read"
      let written := s!"(@var \"{x}\" {← showSort srt})"
      let name ← match (← get).variables[written]? with
        | some name => pure name
        | none =>
          let name ← nameTerm written
          modify fun s => { s with variables := s.variables.insert written name }
          pure name
      inner := inner.insert x name
      all := name :: all
    return app q [showList all.reverse, ← raw source names inner body]
  | .list [.reserved "as", .symbol "set.empty", srt] => return s!"(as set.empty {← showSort srt})"
  | .list [.reserved "as", t, _] => again t
  | .list [.reserved "_", .symbol f, .numeral w] =>
    match (f.dropPrefix? "bv").bind (·.toNat?) with
    | some n => return showWord w n
    | none => throw s!"the term {f}"
  | .list (.list (.reserved "_" :: .symbol f :: indices) :: args) =>
    unless readIndexed.contains f do strange
    return app f ((← indices.mapM again) ++ (← args.mapM again))
  | .list (.symbol f :: args) =>
    let args ← args.mapM again
    match source.builder.globals[f]? with
    | some (.function ..) => call f args
    | some _ => return app (Sexp.quote f) args
    | none =>
      if f.startsWith "is-" && source.builder.globals.contains (f.drop 3).toString then
        return app "is" (Sexp.quote (f.drop 3).toString :: args)
      unless readOperators.contains f || keptOperators.contains f do strange
      -- The reader can find out whether two regular expressions match the same strings.
      if (f == "=" || f == "distinct") && args.any (isRegex (← get).lines) then strange
      return app f args
  | _ => throw "a term that cannot be read"

/-! ## Terms of the problem -/

/-- A term with this operator, or what is missing to print it. -/
def showTerm (names : Names) (sortOf : Nat → Option Srt) (n : Node) (args : List String) : Except String String :=
  let word (f : String) := app f args
  let sortText := Printer.showSort names.toNames
  let varText (l : Nat) (s : Srt) : String := s!"(@var \"@v{l}\" {sortText s})"
  let binder (l : Nat) (s : Srt) : String := app "forall" (app "@list" [varText l s] :: args)
  match n.op with
  | .const x _ | .apply x .. => .ok (word (Sexp.quote x))
  | .var l s => .ok (varText l s)
  | .forall l s => .ok (binder l s)
  | .witness l s => .ok (app "@witness" [binder l s])
  | .bool b => .ok (toString b)
  | .int n => .ok (toString n)
  | .not => .ok (word "not")
  | .and => .ok (word "and")
  | .or => .ok (word "or")
  | .eq => .ok (word "=")
  | .distinct => .ok (word "distinct")
  | .ite => .ok (word "ite")
  | .add | .realAdd => .ok (word "+")
  | .mul | .realMul => .ok (word "*")
  | .le | .realLe => .ok (word "<=")
  | .div k => .ok (app "div" (args ++ [toString k]))
  | .mod k => .ok (app "mod" (args ++ [toString k]))
  | .quotient => .ok (word "div")
  | .remainder => .ok (word "mod")
  | .real q => .ok (showReal q)
  | .realDiv => .ok (word "/")
  | .toReal => .ok (word "to_real")
  | .floor => .ok (word "to_int")
  | .word w n => .ok (showWord w n)
  | .wordUnary .not _ => .ok (word "bvnot")
  | .wordUnary .neg _ => .ok (word "bvneg")
  | .wordUnary .lowest _ => .ok (word "@lowest")
  | .wordUnary .highest _ => .ok (word "@highest")
  | .wordBinary f _ => match f with
    | .and => .ok (word "bvand")
    | .or => .ok (word "bvor")
    | .xor => .ok (word "bvxor")
    | .add => .ok (word "bvadd")
    | .mul => .ok (word "bvmul")
    | .udiv => .ok (word "bvudiv")
    | .urem => .ok (word "bvurem")
    | .shl => .ok (word "bvshl")
    | .lshr => .ok (word "bvlshr")
  | .wordLt => .ok (word "bvult")
  | .concat _ => .ok (word "concat")
  | .extract h l => .ok (app "extract" (toString h :: toString l :: args))
  | .zeroExtend k => .ok (app "zero_extend" (toString k :: args))
  | .signExtend _ k => .ok (app "sign_extend" (toString k :: args))
  | .wordToInt => .ok (word "ubv_to_int")
  | .intToWord w => .ok (app "int_to_bv" (toString w :: args))
  | .construct d c => .ok (word (names.constructors.getD (d, c) s!"@{c}"))
  | .select d c k => .ok (word (names.selectors.getD (d, c, k) s!"@{k}"))
  | .test d c => .ok (app "is" (names.constructors.getD (d, c) s!"@{c}" :: args))
  | .read => .ok (word "select")
  | .write => .ok (word "store")
  | .difference => match (n.args.head?).bind sortOf with
    | some (.set _) => .ok (word "@sets_deq_diff")
    | _ => .ok (word "@array_deq_diff")
  | .emptySet s => .ok s!"(as set.empty {sortText (.set s)})"
  | .singleton => .ok (word "set.singleton")
  | .setOp .union => .ok (word "set.union")
  | .setOp .inter => .ok (word "set.inter")
  | .setOp .minus => .ok (word "set.minus")
  | .member => .ok (app "set.member" args.reverse)
  | .isSingleton _ => .ok (word "set.is_singleton")
  | .text f => .ok (showTextOp f args)

/-- The terms that a line is about. -/
def lineTerms (nodes : Array Node) (l : Line) : List Nat :=
  let ofFact (f : Fact) : Nat := (f.canonical (nodes[·]?)).term
  let ofSays : Says → List Nat
    | .fact f => [ofFact f]
    | .cover fs | .clause fs _ => fs.map ofFact
    | .wires t _ => [t]
  match l with
  | .assertion _ f | .assume f => [ofFact f]
  | .close _ _ f says => ofFact f :: ofSays says
  | .step _ says _ args => ofSays says ++ args.flatMap fun
    | .fact f => [ofFact f]
    | .term t => [t]
    | .terms ts => ts
    | .says s => ofSays s
    | _ => []

/-- Which gates the lines need. -/
def usedGates (p : Proof) : Array Bool :=
  let ofSays : Says → List Nat
    | .clause _ ws => ws
    | .wires _ w => w.all
    | _ => []
  let ofLine : Line → List Nat
    | .step _ says _ _ | .close _ _ _ says => ofSays says
    | _ => []
  let mark (used : Array Bool) (w : Nat) : Array Bool := used.setIfInBounds (w / 2) true
  let used := p.lines.foldl (init := Array.replicate p.gates.size false) fun used l => (ofLine l).foldl mark used
  p.gates.size.fold (init := used) fun k _ used =>
    let i := p.gates.size - 1 - k
    match used.getD i false, p.gates.getD i default with
    | true, .both a b => mark (mark used a) b
    | _, _ => used

/-- How each gate is written that the lines need, and definitions of names for these. -/
def showGates (p : Proof) (used : Array Bool) (texts : Array String) : Array String × Array String := Id.run do
  let mut names := Array.mkEmpty p.gates.size
  let mut lines := #[]
  for h : i in [0:p.gates.size] do
    if !used.getD i false then names := names.push ""
    else match p.gates[i] with
      | .false => names := names.push "false"
      | .input t => names := names.push (texts.getD t "")
      | g =>
        let wire (w : Nat) : String :=
          if w % 2 == 0 then names.getD (w / 2) "" else app "not" [names.getD (w / 2) ""]
        let text := match g with
          | .bit t k => app "=" [app "extract" [toString k, toString k, texts.getD t ""], "#b1"]
          | .both a b => app "@gate" [wire a, wire b]
          | _ => ""
        lines := lines.push s!"(define @g{i} () {text})"
        names := names.push s!"@g{i}"
  return (names, lines)

/-- How each term is written that the lines need, and definitions of names for some of them. -/
def showTerms (names : Names) (p : Proof) (used : Array Bool) : Except String (Array String × Array String) := do
  let size := p.nodes.size
  let count := p.lines.foldl (init := Array.replicate size 0) fun count l =>
    (lineTerms p.nodes l).foldl (fun count t => count.modify t (· + 1)) count
  let count := p.gates.size.fold (init := count) fun i _ count => match used.getD i false, p.gates[i] with
    | true, .input t | true, .bit t _ => count.modify t (· + 1)
    | _, _ => count
  let count := size.fold (init := count) fun k _ count =>
    let i := size - 1 - k
    if count.getD i 0 == 0 then count
    else (p.nodes.getD i default).args.foldl (fun count a => count.modify a (· + 1)) count
  let mut texts := Array.replicate size ""
  let mut lines := #[]
  for i in [0:size] do
    let uses := count.getD i 0
    if uses != 0 then
      let n := p.nodes.getD i default
      let text ← showTerm names (p.sorts.getD · none) n (n.args.map (texts.getD · ""))
      if text.startsWith "(" && (uses > 1 || text.length > 200) then
        lines := lines.push s!"(define @t{i} () {text})"
        texts := texts.set! i s!"@t{i}"
      else texts := texts.set! i text
  return (texts, lines)

/-! ## Lines -/

/-- A fact as a formula. -/
def showFact (names : Names) (p : Proof) (texts : Array String) (f : Fact) : String :=
  let f := f.canonical (p.nodes[·]?)
  let t := texts.getD f.term ""
  let number := match p.sorts.getD f.term none with
    | some (.word _) => app "ubv_to_int" [t]
    | _ => t
  let signed (b : Bool) (formula : String) : String := if b then formula else app "not" [formula]
  match f with
  | .holds _ b => signed b t
  | .least _ n => app "<=" [toString n, number]
  | .most _ n => app "<=" [number, toString n]
  | .above _ ⟨q, strict⟩ => app (if strict then "<" else "<=") [showReal q, t]
  | .below _ ⟨q, strict⟩ => app (if strict then "<" else "<=") [t, showReal q]
  | .built _ d c b => signed b (app "is" [names.constructors.getD (d, c) s!"@{c}", t])
  | .text _ s b => signed b (app "=" [t, Printer.showText s])
  | .bit _ k b => app "=" [app "extract" [toString k, toString k, t], if b then "#b1" else "#b0"]

/-- Whether a quantifier has other numbers for its variables than its place in the term says. This is so if it
comes from a `let` that is further out. -/
partial def isRenumbered (nodes : Array Node) (root : Nat) : Bool :=
  let rec go (i depth : Nat) : StateM (Std.HashSet (Nat × Nat)) Bool := do
    if (← get).contains (i, depth) then return false
    modify (·.insert (i, depth))
    let n := nodes.getD i default
    match n.op with
    | .forall l _ | .witness l _ => if l != depth then return true else n.args.anyM (go · (depth + 1))
    | _ => n.args.anyM (go · depth)
  (go root 0).run' {}

/-- A proof as text, and what the statistics say about it. -/
structure Printed where
  lines : Array String := #[]
  /-- How many assertions the proof needs. -/
  assertions : Nat := 0
  /-- How many steps there are for each rule. -/
  rules : Shares := {}
  /-- What the steps with the rule `todo` say is missing, and how often. -/
  missing : Shares := {}

namespace Printed

private def plus (all : Shares) (name : String) : Shares := all.alter name fun n => some (n.getD 0 + 1)

/-- Add a line with a step. -/
def step (p : Printed) (text rule : String) (missing : Option String := none) : Printed :=
  { p with
    lines := p.lines.push text, rules := plus p.rules rule
    missing := (missing.map (plus p.missing)).getD p.missing }

/-- The numbers, as an engine tells its own. The last event is for the time that printing takes. -/
def events (p : Printed) : List Event :=
  let shares (name : String) (all : Shares) : List Event :=
    all.toList.map fun (part, n) => { part, shares := [(name, n)], inner := true }
  shares "rules" p.rules ++ shares "missing" p.missing ++
    [{ part := "print", counts := [("made", 1), ("assertions", p.assertions)] }]

end Printed

/-- The text of a proof, line by line. -/
def showProof (source : Source) (p : Proof) : Except String Printed := do
  let names := Names.ofBuilder source.builder
  let used := usedGates p
  let (texts, definitions) ← showTerms names p used
  let (gates, gateDefinitions) := showGates p used texts
  let fact := showFact names p texts
  let wire (w : Nat) : String :=
    let gate := gates.getD (w / 2) ""
    if w % 2 == 0 then gate else if gate == "false" then "true" else app "not" [gate]
  let says : Says → String
    | .fact f => fact f
    | .cover [] | .clause [] [] => "false"
    | .cover fs => app "or" (fs.map fact)
    | .clause fs ws => app "or" (fs.map fact ++ ws.map wire)
    | .wires t w =>
      let bits (ws : List Nat) : String := app "@from_bools" (ws.map wire)
      app "=" [texts.getD t "", match w with
        | .formula w => wire w
        | .word ws => bits ws
        | .number ws => app "sbv_to_int" [bits ws]]
  let arg : Arg → String
    | .fact f => fact f
    | .term t => texts.getD t ""
    | .terms ts => showList (ts.map (texts.getD · ""))
    | .number q => showNumber q
    | .numbers qs => showList (qs.map showNumber)
    | .text s => Script.quoteString s
    | .says s => says s
    | .bool b => toString b
  let line (i : Nat) : String := s!"@p{i}"
  let step (command : String) (i : Nat) (what rule : String) (premises : List Nat) (args : List Arg) : String :=
    let args := if args.isEmpty then "" else s!" :args ({" ".intercalate (args.map arg)})"
    s!"({command} {line i} {what} :rule {rule} :premises ({" ".intercalate (premises.map line)}){args})"
  -- Parts of the assertions that the reader did not make can differ from the nodes that the engine had.
  let before := (Reader.problem source.builder (source.assertions.map (·.2))).recognize
  let same := p.nodes.size.fold (init := Array.mkEmpty p.nodes.size) fun i _ (same : Array Bool) =>
    same.push (before.nodes[i]? == some p.nodes[i] && p.nodes[i].args.all (same.getD · false))
  let mut state : Raw := {}
  let mut printed : Printed := {}
  let mut assumptions := #[]
  for h : i in [0:p.lines.size] do
    match p.lines[i] with
    | .assertion k f =>
      let some (t, _) := source.assertions[k]? | throw "an assertion that the script does not have"
      let (text, next) ← (raw source names {} t).run { state with strange := false }
      state := next
      assumptions := assumptions.push s!"(assume @a{k} {text})"
      let rule := if (p.nodes.getD f.term default).op matches .distinct then "read_distinct" else "read"
      let kept := !next.strange && same.getD (before.asserts.getD k 0) false
      printed :=
        if kept && isRenumbered p.nodes f.term then
          printed.step s!"(step {line i} {fact f} :rule read_as :premises (@a{k}) :args ({fact f}))" "read_as"
        else if kept then printed.step s!"(step {line i} {fact f} :rule {rule} :premises (@a{k}))" rule
        else printed.step s!"(step {line i} {fact f} :rule todo :premises () :args (\"read\"))" "todo" "read"
    | .assume f => printed := { printed with lines := printed.lines.push s!"(assume-push {line i} {fact f})" }
    | .step rule what premises args =>
      let missing := match rule, args with
        | "todo", .text why :: _ => some why
        | _, _ => none
      printed := printed.step (step "step" i (says what) rule premises args) rule missing
    | .close _ last f what =>
      printed := printed.step (step "step-pop" i (says what) "cover" [last] [.fact f]) "cover"
  return { printed with
    lines := state.lines ++ assumptions ++ definitions ++ gateDefinitions ++ printed.lines
    assertions := assumptions.size }

/-- The text of a proof that belongs to a question of a script, which comes after `question` others. -/
def print (input : ByteArray) (p : Proof) (question : Nat := 0) : Except String Printed := do
  showProof (← Source.read input question) p

end Eremos.ProofPrinter
