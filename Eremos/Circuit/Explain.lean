import Eremos.Circuit.Clauses
import Eremos.Cover.Explain

/-!
# From a refutation of a circuit to a proof

This goes through what the checker does and writes down why, as lines of a `Proof`:

* The wires of each term: an equation, by the rule `circuit` for its operator. If a step uses the wires of
  another term, then the rule `chain` puts the reason and the wires of that term together.
* The clauses that the refutation needs: `gate` for those of gates. The others come from facts about terms
  (`Fact`), for which `Eremos/Cover/Explain.lean` has the reasons. The rules `wire`, `wires` and `same_wires`
  replace the terms by their wires.
* The clauses that were learned: `propagate`.

As for covers, nothing here is trusted or proven. What it cannot explain gets a line with the rule `todo`.
-/

namespace Eremos.Circuit.Explain

open Proof (Says Arg Line Gate)
open Cover.Explain

/-- Whether `circuit` has a circuit for an operator and such arguments. If not, then the term gets inputs. -/
def isBuilt (op : Op) (args : List Bundle) : Bool :=
  match op, args with
  | .bool _, [] | .word .., [] | .int _, [] => true
  | .not, [.bool _] | .and, [.bool _, .bool _] | .or, [.bool _, .bool _] | .eq, [.bool _, .bool _]
  | .ite, [.bool _, .bool _, .bool _] => true
  | .eq, [.word u _, .word v _] | .wordLt, [.word u _, .word v _] | .wordBinary .., [.word u _, .word v _]
  | .ite, [.bool _, .word u _, .word v _] => u == v
  | .wordUnary .not _, [.word ..] | .wordUnary .neg _, [.word ..] | .concat _, [.word .., .word ..]
  | .extract .., [.word ..] | .zeroExtend _, [.word ..] | .signExtend .., [.word ..] => true
  | .ite, [.bool _, .number .., .number ..] | .eq, [.number .., .number ..] | .le, [.number .., .number ..]
  | .add, [.number .., .number ..] | .mul, [.number .., .number ..] => true
  | _, _ => false

def wiresOf : Bundle → Proof.Wires
  | .bool r => .formula (literal r)
  | .word _ v => .word (v.toList.map literal)
  | .number _ v => .number (v.toList.map literal)

/-- A clause without the same member twice. -/
def clauseOf (ws : List Nat) : Says := .clause [] ws.eraseDups

/-- The line that says which wires each node has. -/
abbrev Known := Array (Option Nat)

def lineFor (known : Known) (i : Nat) : M Nat := (known.getD i none).getM

/-- Say which wires a term has. -/
def sayWires (rule : String) (i : Nat) (w : Proof.Wires) (premises : List Nat) (args : List Arg) : M Nat :=
  push (.step rule (.wires i w) premises args)

/-- Say which wires a term has by the rule for its operator. -/
def built (known : Known) (i : Nat) (args : List Nat) (w : Proof.Wires) : M Nat := do
  sayWires "circuit" i w (← args.mapM (lineFor known)) [.term i]

/-! ## Terms that are equal -/

/-- Say that two bit-vectors are equal, or that they are not. If not because of their sums, then because of the
values of terms without constants. -/
def compareWords (q : Problem) (t : Context) (i j : Nat) (v : Bool) : M Nat := do
  let e ← mkEq i j
  bySums e v <|> do
    let rec learnValue (depth i : Nat) : M Unit := do
      if let depth + 1 := depth then
        if let some n := q.nodes[i]? then
          n.args.forM (learnValue depth)
          shrink q t.tables.get (.node i)
    learnValue 8 i
    learnValue 8 j
    if v then
      let (_, first) ← pinned i
      let (_, second) ← pinned j
      connect (first ++ second) i j
    else apart e i j

/-- Two formulas are equal if each of them implies the other. -/
def equivalent (i j : Nat) (imply : (k l : Nat) → (v : Bool) → Nat → M Nat) : M Nat := do
  let one (v : Bool) : M Nat := do
    -- The facts are in the order that the rule wants, so both assumptions have to be used.
    let (f, g) ← pure (← canonical (.holds i !v), ← canonical (.holds j v))
    let first ← push (.assume f.opposite)
    let second ← push (.assume g.opposite)
    let last ← sayFalse "clash" [← imply i j v first, second]
    let inner ← push (.close second last g (.cover [g]))
    push (.close first inner f (.cover [f, g]))
  let e := Proof.Fact.holds (← mkEq i j) true
  say "equivalent" e [← one true, ← one false]

/-- Why two nodes are equal. -/
def explainSame (q : Problem) (t : Context) (i j : Nat) : Why → M Nat
  | .equation e => do
    let some ⟨.eq, [a, b]⟩ ← node e | failure
    connect [(a, b, ← need (.holds e true))] i j
  | .written => do
    let some ⟨.read, [w, k]⟩ ← node i | failure
    let some ⟨.write, [_, l, _]⟩ ← node w | failure
    let r ← mkNode .read [w, l]
    let e := Proof.Fact.holds (← mkEq r j) true
    let line ← say "read_written" e [] [.fact e]
    if k == l then return line
    connect [(i, r, ← congruence [(k, l, ← compareWords q t k l true)] i r), (r, j, line)] i j
  | .kept => do
    let some ⟨.read, [w, k]⟩ ← node i | failure
    let some ⟨.write, [_, l, _]⟩ ← node w | failure
    let (e, no) ← pure (Proof.Fact.holds (← mkEq i j) true, Proof.Fact.holds (← mkEq l k) true)
    let either ← push (.step "read_kept" (.cover [e, no]) [] [.fact e, .fact no])
    selecting e either [← compareWords q t l k false]
  | .through e => do
    let some ⟨.eq, [a, b]⟩ ← node e | failure
    congruence [(a, b, ← need (.holds e true))] i j
  | .mirrored => byRule "flip"
  | .rearranged => do
    equivalent i j fun k l v line => do
      let (some m, some n) := (← node k, ← node l) | failure
      match m.op, n.op with
      | .eq, .eq =>
        if v then
          let weights (w : Rat) := linearEquation l n [(line, w)]
          weights 1 <|> weights (-1)
        else
          refuting (.holds l false) fun start => do
            let weights (w : Rat) := linearEquation k m [(start, w)]
            sayFalse "clash" [← weights 1 <|> weights (-1), line]
      | _, _ => linear (.holds l v) [(line, 1)]
  | .summed .. => compareWords q t i j true
  | .multiplied .. => byRule "same_word_polynomial"
  | .balanced .. => byRule "same_difference"
where
  byRule (rule : String) : M Nat := do
    let e := Proof.Fact.holds (← mkEq i j) true
    say rule e [] [.fact e]
  /-- An equation of numbers that follows from another one. -/
  linearEquation (e : Nat) (n : Node) (premises : Weights) : M Nat := do
    let [a, b] := n.args | failure
    let op : Op := if (← sortOf a) == some .real then .realLe else .le
    let (p, q) := (← mkNode op [a, b], ← mkNode op [b, a])
    say "pin" (.holds e true) [← linear (.holds p true) premises,
      ← linear (.holds q true) (premises.map fun (l, w) => (l, -w))]

/-- Why a node is a choice between two others, and the line that says so. -/
def explainChoice (i e : Nat) : M Nat := do
  let f := Proof.Fact.holds (← mkEq i e) true
  let isWrite : Bool ← match ← node i with
    | some ⟨.read, [w, _]⟩ => pure ((← node w) matches some ⟨.write, _⟩)
    | _ => pure false
  say (if isWrite then "read_choice" else "branches") f [] [.fact f]

/-- Say which wires a node has after a step. `before` are the wires of the nodes before it. -/
def explainStep (q : Problem) (t : Context) (before : Array (Option Bundle)) (known : Known) (s : Step)
    (w : Proof.Wires) : M Nat := do
  let isTrue (i : Nat) (line : Nat) (w : Proof.Wires) : M Nat :=
    sayWires (if w.all == [1] then "pin_true" else "pin_false") i w [line] [.says (.wires i w)]
  match s with
  | .node i =>
    let some n := t.node i | failure
    match n.args.mapM fun a => before.getD a none with
    | some args =>
      if isBuilt n.op args then
        if let .int _ := n.op then sayWires "integer_wires" i w [] [.says (.wires i w)]
        else built known i n.args w
      else sayWires "inputs" i w [] [.term i]
    | none => sayWires "inputs" i w [] [.term i]
  | .same i j why =>
    sayWires "chain" i w [← explainSame q t i j why, ← lineFor known j] [.says (.wires i w)]
  | .choice i c x y =>
    let e ← mkNode .ite [c, x, y]
    sayWires "chain" i w [← explainChoice i e, ← built known e [c, x, y] w] [.says (.wires i w)]
  | .constant i =>
    let f := Proof.Fact.holds i (w.all == [1])
    let (line, _) ← explainAxiom q t.tables.get [(i, .bool (w.all == [1]))] (.node i) [f]
    isTrue i line w
  | .known i => isTrue i (← need (.holds i (w.all == [1]))) w

/-! ## Facts -/

/-- Equations between the arguments of two calls. -/
def equalArguments (q : Problem) (t : Context) (equations : List (Option Nat)) (m n : Node) : M Edges := do
  let mut edges := []
  for ((x, y), e) in (m.args.zip n.args).zip equations do
    match e with
    | some e =>
      let some ⟨.eq, [a, b]⟩ ← node e | failure
      if a != b then edges := (a, b, ← need (.holds e true)) :: edges
    | none => if x != y then edges := (x, y, ← compareWords q t x y true) :: edges
  return edges

/-- A cover that says that an equation holds if others do. `body` gets the edges for these. -/
def sayEquation (e : Nat) (others : List Nat) (body : M Edges) : M (Nat × List Proof.Fact) := do
  let some ⟨.eq, [a, b]⟩ ← node e | failure
  let members ← (.holds e true :: others.map (.holds · false)).mapM canonical
  sayCover [] members do
    let line ← connect (← body) a b
    refute (← sayFalse "clash" [line, ← need (.holds e false)])

def edgeOf (e : Nat) : M (Nat × Nat × Nat) := do
  let some ⟨.eq, [a, b]⟩ ← node e | failure
  return (a, b, ← need (.holds e true))

/-- Say a fact about nodes as a cover. -/
def explainFact (q : Problem) (t : Context) (f : Fact) : M (Nat × List Proof.Fact) := do
  match f with
  | .congruence m n equations result => do
    let (some x, some y) := (t.node m, t.node n) | failure
    let same : M (Nat × Nat × Nat) := return (m, n, ← congruence (← equalArguments q t equations x y) m n)
    let others := equations.filterMap id
    match result with
    | .wires => sayEquation (← mkEq m n) others do return [← same]
    | .equal e => sayEquation e others do return [← same]
    | .implied k l => sayEquation k (l :: others) do return [← same, ← edgeOf l]
  | .difference e r => do
    let cover : Cover.Cover := [(e, .bool true), (r, .bool false)]
    explainAxiom q t.tables.get cover (.element (.difference e r)) [.holds e true, .holds r false]
  | .chain _ path result => sayEquation result path (path.mapM edgeOf)
  | .apart d e => do
    let some ⟨.eq, [a, b]⟩ ← node e | failure
    let some ⟨.distinct, args⟩ ← node d | failure
    let (some i, some j) := (args.idxOf? a, args.idxOf? b) | failure
    sayCover [] [.holds d false, .holds e false] do
      let no ← say "not_distinct" (.holds d false) [← need (.holds e true)] [.fact (.holds d true), .number i, .number j]
      refute (← sayFalse "clash" [no, ← need (.holds d true)])
  | .repeated d => do
    let some ⟨.distinct, args⟩ ← node d | failure
    let some (a, i) := args.zipIdx.find? fun (a, i) => (args.drop (i + 1)).contains a | failure
    let some j := (args.drop (i + 1)).idxOf? a | failure
    let e := Proof.Fact.holds (← mkEq a a) true
    let line ← say "chain" e [] [.fact e]
    let f := Proof.Fact.holds d false
    return (← say "not_distinct" f [line] [.fact (.holds d true), .number i, .number (i + 1 + j : Nat)], [f])
  | .choice i e isFirst => do
    let (some ⟨.ite, [c, _, _]⟩, some ⟨.eq, [a, b]⟩) := (← node i, ← node e) | failure
    let members ← [.holds c !isFirst, .holds e true].mapM canonical
    sayCover [] members do
      let (x, line) ← branch i isFirst
      refute (← sayFalse "clash" [← connect [(i, x, line)] a b, ← need (.holds e false)])
  | .cell parts reasons => do
    let members ← parts.mapM fun (i, v) => canonical (.holds i !v)
    sayCover (parts.map fun (i, v) => (i, .bool !v)) members do
      for r in reasons do shrink q t.tables.get r
      unless ← isRefuted do refute (← missing (.cover []) "cell")
  | .law i parts => do
    let members ← parts.mapM fun (i, v) => canonical (.holds i v)
    explainAxiom q t.tables.get (parts.map fun (i, v) => (i, .bool v)) (.node i) members

/-- What a fact is called where a rule is missing. -/
def nameOf (t : Context) : Fact → String
  | .congruence .. => "congruence"
  | .difference .. => "element"
  | .chain .. => "equal"
  | .apart .. | .repeated _ => "distinct"
  | .choice .. => "choice"
  | .cell .. => "cell"
  | .law i _ => Cover.Explain.nameOf t.problem.nodes (.node i)

/-! ## Clauses -/

/-- What is needed to say clauses. -/
structure Table where
  problem : Problem
  context : Context
  build : Build
  /-- For each clause that comes from what is known of a node, the node. -/
  outputs : Std.HashMap Clause Nat := {}
  facts : Array Fact
  /-- For each clause that comes from a fact, the index of this one and of the clause in it. -/
  places : Std.HashMap Clause (Nat × Nat) := {}
  known : Known

/-- The clause for a cover: the wire of each fact in it. Facts that `kept` holds stay. -/
def throughWires (x : Table) (line : Nat) (members : List Proof.Fact) (kept : Proof.Fact → Bool := fun _ => false) :
    M (Nat × List Proof.Fact × List Nat) := do
  let mut premises := []
  let mut ws := []
  for f in members do
    unless kept f do
      let .holds i v := f | failure
      let some w := literalOf x.build i v | failure
      premises := (← lineFor x.known i) :: premises
      ws := w :: ws
  let (facts, rest) := (members.filter kept, ws.reverse.eraseDups)
  return (← push (.step "wires" (.clause facts rest) (line :: premises.reverse) []), facts, rest)

/-- Say a clause that comes from a fact. `covers` has the facts that have been said as covers. -/
def explainClause (x : Table) (c : Clause) (covers : Std.HashMap Nat (Nat × List Proof.Fact)) :
    M (Nat × Std.HashMap Nat (Nat × List Proof.Fact)) := do
  let some (k, j) := x.places[c]? | failure
  let some f := x.facts[k]? | failure
  let (cover, covers) ← match covers[k]? with
    | some cover => pure (cover, covers)
    | none =>
      let cover ← explainFact x.problem x.context f
      pure (cover, covers.insert k cover)
  let (line, members) := cover
  if members.isEmpty then
    refute line
    return (line, covers)
  match f with
  | .congruence m n _ .wires =>
    let e := Proof.Fact.holds (← mkEq m n) true
    let (line, facts, rest) ← throughWires x line members (· == e)
    if facts.isEmpty then return (line, covers)
    let bits (i : Nat) : List Nat := match x.build.done.getD i none with
      | some b => (wiresOf b).all
      | none => []
    let (k, v) := (j / 2, j % 2 == 0)
    let (some a, some b) := ((bits m)[k]?, (bits n)[k]?) | failure
    let ws := if v then a :: negated b :: rest else negated a :: b :: rest
    return (← push (.step "same_wires" (clauseOf ws) [line, ← lineFor x.known m, ← lineFor x.known n]
      [.number k, .bool v]), covers)
  | _ =>
    let (line, _) ← throughWires x line members
    return (line, covers)

/-- Say a clause that the refutation starts with. -/
def sayClause (x : Table) (c : Clause) (covers : Std.HashMap Nat (Nat × List Proof.Fact)) :
    M (Nat × Std.HashMap Nat (Nat × List Proof.Fact)) := do
  let says := clauseOf c.toList
  let k := c.foldl (init := 0) fun k l => max k (l / 2)
  if ((shape x.build.gates k).clauses k).contains c then
    return (← push (.step "gate" says [] [.says says]), covers)
  if let some i := x.outputs[c]? then
    let some (some v) := x.context.known.values[i]? | failure
    let f ← canonical (.holds i v)
    return (← push (.step "wire" says [← need f, ← lineFor x.known f.term] []), covers)
  explainClause x c covers

/-! ## The whole proof -/

/-- The proof that a refutation is. `q` is the problem `p` with more terms. -/
def proof (p q : Problem) (steps : Array Step) (facts : Array Fact) (clauses : Array Clause)
    (actions : Array Std.Tactic.BVDecide.LRAT.IntAction) : Proof := Id.run do
  let t := Context.of q
  let tables := t.tables.get
  let mut s := start q tables
  -- What the assertions say about the nodes below them.
  for back in [0:q.nodes.size] do
    let i := q.nodes.size - 1 - back
    if t.known.values[i]!.isSome && s.refuted.isNone then
      if q.nodes[i]!.op matches .and | .or | .not then
        s := ((shrink q tables (.node i)).run s).2
  if s.refuted.isSome then return finish p s "known"
  -- The wires of all nodes.
  let mut build := Build.empty q.nodes.size
  let mut known : Known := Array.replicate q.nodes.size none
  for st in steps do
    let before := build.done
    build := build.step t st
    let i := match st with
      | .node i | .same i .. | .choice i .. | .constant i | .known i => i
    if let some b := build.done.getD i none then
      let w := wiresOf b
      let (line, next) := (explainStep q t before known st w <|> missing (.wires i w) (nameOfStep st)).run s
      s := next
      known := known.set! i line
  -- The clauses at the start.
  let values := t.known.values
  let outputs := values.size.fold (init := {}) fun i _ (all : Std.HashMap Clause Nat) =>
    match values[i], build.done.getD i none with
    | some v, some (.bool r) => all.insertIfNew #[literal (.mk r.gate (r.invert ^^ !v))] i
    | _, _ => all
  let mut places := {}
  for h : k in [0:facts.size] do
    for (c, j) in (facts[k].clauses t build).zipIdx do places := places.insertIfNew c (k, j)
  let x : Table := { problem := q, context := t, build, outputs, facts, places, known }
  let mut lines : Array Nat := Array.mkEmpty (clauses.size + actions.size)
  let mut covers := {}
  for c in clauses do
    if s.refuted.isSome then return done s x
    let why := match places[c]? with
      | some (k, _) => nameOf t (facts.getD k default)
      | none => "clause"
    let (said, next) := (attempt (sayClause x c covers) <|>
      return (← missing (clauseOf c.toList) why, covers)).run s
    s := next
    if let some (line, more) := said then
      lines := lines.push line
      covers := more
  -- What was learned from them.
  for a in actions do
    let (ws, hints) : List Nat × Array Nat := match a with
      | .addEmpty _ hints => ([], hints)
      | .addRup _ c hints =>
        (c.toList.map fun l => 2 * (l.natAbs - 1) + (if l < 0 then 1 else 0), hints)
      | _ => ([], #[])
    let says := clauseOf ws
    let line := s.lines.size
    let premises := hints.toList.map fun h => lines.getD (h - 1) 0
    s := { s with lines := s.lines.push (.step "propagate" says premises [.says says]) }
    lines := lines.push line
    if ws.isEmpty then s := { s with refuted := some line }
  return done s x
where
  done (s : State) (x : Table) : Proof :=
    let gates : Array Gate := x.build.gates.decls.map fun
      | .false => .false
      | .atom b =>
        if x.context.sort b.var matches some .bool then .input b.var else .bit b.var b.idx.val
      | .gate l r => .both (literal l) (literal r)
    { finish x.problem s "circuit" with gates }
  nameOfStep : Step → String
    | .node _ => "circuit"
    | .same _ _ why => match why with
      | .equation _ => "equation"
      | .written | .kept | .through _ => "read"
      | .mirrored => "flip"
      | .rearranged => "rearranged"
      | .summed .. => "summed"
      | .balanced .. => "balanced"
      | .multiplied .. => "multiplied"
    | .choice .. => "branches"
    | .constant _ => "constant"
    | .known _ => "known"

end Eremos.Circuit.Explain
