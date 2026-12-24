import Eremos.Cover.Classes
import Eremos.Rules

/-!
# Finding useful instances

A quantifier says something about every value, so the search has to choose the terms to put
for its variables. It looks for terms that match the quantifier's patterns, where a term
can be replaced by any other that is equal in the current cell.

It then works out what each instance says in the cell. One that is true there is of no use.
One that is false there refutes the cell, so it is better than all others.
-/

namespace Eremos.Cover

/-- What the search knows in a cell. -/
structure View where
  graph : Graph
  doms : Array Dom
  classes : Classes
  /-- The terms that matter in the cell, by their operators, for those in patterns. -/
  terms : Std.HashMap Nat (Array Nat) := {}
  relevant : Array Bool
  /-- One relevant term of each class, by sorts, those of early instances first. Few
  quantifiers need this. -/
  ofSort : Thunk (Std.HashMap Srt (Array Nat)) := .pure {}

namespace View

def root (v : View) (t : Nat) : Nat := v.classes.root.getD t t

/-- `marked` are the relevant terms, `byHead` those that are not constants for each operator, by
its first node, and `heads` are the operators to match. -/
def ofCell (graph : Graph) (doms : Array Dom) (classes : Classes) (relevant : Array Bool)
    (marked : Array Nat) (byHead : Array (Array Nat)) (heads : Std.HashSet Nat) : View := Id.run do
  let mut v : View := { graph, doms, classes, relevant }
  let mut terms := v.terms
  for h in heads do
    if graph.nodes[h]!.op.isFunction then
      -- One of the applications to equal arguments is enough.
      let mut seen : Std.HashSet (List Nat) := {}
      let mut some_ := #[]
      for t in byHead[h]! do
        let key := graph.nodes[t]!.args.map v.root
        unless seen.contains key do
          seen := seen.insert key
          some_ := some_.push t
      terms := terms.insert h some_
    else terms := terms.insert h byHead[h]!
  let ofSort := Thunk.mk fun _ => Id.run do
    let mut ofSort := {}
    let mut seen : Std.HashSet Nat := {}
    let early := marked.toList.mergeSort fun a b =>
      graph.generation[a]! < graph.generation[b]! ||
        graph.generation[a]! == graph.generation[b]! && a ≤ b
    for t in early do
      let root := classes.root.getD t t
      if seen.contains root then continue
      let some s := graph.sorts[t]! | continue
      if s == .bool then continue
      seen := seen.insert root
      ofSort := ofSort.alter s fun ts => some ((ts.getD #[]).push t)
    return ofSort
  return { v with terms, ofSort }

/-- Whether two terms have to be equal. -/
def same (v : View) (a b : Nat) : Bool :=
  v.root a == v.root b ||
    (v.doms[a]!.point?.isSome && v.doms[a]!.point? == v.doms[b]!.point? &&
      v.graph.sorts[a]! == v.graph.sorts[b]!)

/-- The terms that are equal to one. -/
def equals (v : View) (t : Nat) : Array Nat := v.classes.terms.getD (v.root t) #[t]

/-- Whether an equation between two terms is false in the cell, or between terms that are equal
to them. This goes through the equations about the term that has fewer. -/
def apart (v : View) (a b : Nat) : Bool :=
  let equations (t : Nat) : Array Nat := v.graph.uses.equations[t]!
  let size (t : Nat) : Nat := (v.equals t).foldl (fun n u => n + (equations u).size) 0
  let (a, b) := if size a ≤ size b then (a, b) else (b, a)
  let other := v.root b
  (v.equals a).any fun u => (equations u).any fun e =>
    v.doms[e]!.itv.isFalse && v.graph.nodes[e]!.args.any (v.root · == other)

/-- Whether two terms cannot be equal. -/
def different (v : View) (a b : Nat) : Bool :=
  v.doms[a]!.disjoint v.doms[b]! || (v.classes.apart v.doms (v.root a) (v.root b)).isSome ||
    v.apart a b

end View

/-! ## Matching -/

/-- The term for each variable plus one, or `0`. -/
abbrev Found := Array Nat

/-- The most matches to follow for one pattern. -/
def maxMatches : Nat := 5000

/-- All ways to make a pattern equal to a term. The first variable has level `base`. The
state counts the steps. -/
partial def matchTerm (v : View) (base : Nat) (pattern t : Nat) (found : Found) :
    StateM Nat (List Found) := do
  modify (· + 1)
  let g := v.graph
  let n := g.nodes[pattern]!
  if let .var l s := n.op then
    match found.getD (l - base) 0 with
    | 0 => return if g.sorts[t]! == some s then [found.set! (l - base) (t + 1)] else []
    | u + 1 => return if v.same t u then [found] else []
  else if !g.isOpen pattern then return if v.same pattern t then [found] else []
  else
    let mut all := []
    for u in v.equals t do
      if g.head[u]! == g.head[pattern]! && v.relevant[u]! then
        all := (← matchArgs v base (n.args.zip g.nodes[u]!.args) found) ++ all
    return all
where
  matchArgs (v : View) (base : Nat) : List (Nat × Nat) → Found → StateM Nat (List Found)
    | [], found => return [found]
    | (p, t) :: rest, found => do
      let mut all := []
      for f in ← matchTerm v base p t found do all := (← matchArgs v base rest f) ++ all
      return all

/-- All ways to make each term of a pattern equal to a term of the cell. -/
def matchPattern (v : View) (base count : Nat) (pattern : List Nat) : StateM Nat (List Found) := do
  let mut found : List Found := [Array.replicate count 0]
  for t in pattern do
    let args := v.graph.nodes[t]!.args
    let mut next := []
    let mut size := 0
    for f in found do
      for u in v.terms.getD v.graph.head[t]! #[] do
        if size > maxMatches then break
        let new ← matchTerm.matchArgs v base (args.zip v.graph.nodes[u]!.args) f
        size := size + new.length
        next := new ++ next
    found := next
  return found

/-- The most terms to try for a variable that is in no pattern. -/
def maxTried : Nat := 30

/-- Put terms for the variables that the pattern does not have: any for one that does not
occur in the quantifier, and otherwise all that there are. If there is none, the match has a
`0` left. -/
def complete (v : View) (vars : List (Nat × Srt)) (occurs : Nat × Srt → Bool) (found : Found) :
    StateM Nat (List Found) := do
  let mut all := [found]
  for (x, k) in vars.zipIdx do
    if found.getD k 0 != 0 then continue
    let terms := v.ofSort.get.getD x.2 #[]
    let terms := if occurs x then terms.take maxTried else terms.take 1
    modify (· + all.length * terms.size)
    all := all.flatMap fun f =>
      if terms.isEmpty then [f] else terms.toList.map fun t => f.set! k (t + 1)
    all := all.take maxMatches
  return all

/-! ## What an instance says -/

/-- What is known of a term of an instance: a term that equals it, and its domain. -/
structure Value where
  term : Option Nat := none
  dom : Dom := .any
deriving Inhabited

partial def evaluate (v : View) (base : Nat) (found : Found) (a : Nat) :
    StateM (Std.HashMap Nat Value) Value := do
  let g := v.graph
  if !g.isOpen a then return { term := some a, dom := v.doms[a]! }
  if let some x := (← get)[a]? then return x
  let n := g.nodes[a]!
  let go := evaluate v base found
  let x ← match n.op, n.args with
    | .var l _, _ => match found.getD (l - base) 0 with
      | 0 => pure {}
      | t + 1 => pure { term := some t, dom := v.doms[t]! }
    | .forall .., _ | .witness .., _ => pure {}
    | .and, [b, c] =>
      let x ← go b
      if x.dom.itv.isFalse then pure { dom := .bool false } else pure (apply n.op [x, ← go c])
    | .or, [b, c] =>
      let x ← go b
      if x.dom.itv.isTrue then pure { dom := .bool true } else pure (apply n.op [x, ← go c])
    | .ite, [c, b, d] =>
      let x ← go c
      if x.dom.itv.isTrue then go b
      else if x.dom.itv.isFalse then go d
      else pure (apply n.op [x, ← go b, ← go d])
    | op, args => pure (apply op (← args.mapM go))
  modify (·.insert a x)
  return x
where
  /-- The rules say what follows for a term from what is known of its arguments. -/
  apply (op : Op) (args : List Value) : Value := Id.run do
    let get (j : Nat) : Dom := if j == 0 then .any else (args[j - 1]?.map (·.dom)).getD .any
    let mut dom : Dom := .any
    for (j, d) in implied get 0 ⟨op, List.range' 1 args.length⟩ do
      if j == 0 then dom := dom.meet d
    let some terms := args.mapM (·.term) | return { dom }
    if op == .eq then
      if let [a, b] := terms then
        if v.same a b then return { dom := .bool true }
        if v.different a b then return { dom := .bool false }
    let known := match op with
      | .apply .. => do
        v.classes.applications[(← v.graph.heads[op]?, terms.map v.root)]?
      | _ => v.graph.index[(⟨op, terms⟩ : Node)]?
    match known with
    | some t => return { term := some t, dom := dom.meet v.doms[t]! }
    | none => return { dom }

structure Match where
  quantifier : Nat
  /-- The terms for the variables, or `none` where any will do. -/
  terms : List (Option Nat)
  generation : Nat
  /-- The instance is false in the cell. -/
  refutes : Bool
deriving Inhabited

/-- The instances of a quantifier that say something new in the cell. Without `patterns`,
these are for all terms of the right sorts. -/
def matches_ (v : View) (usePatterns : Bool) (q : Nat) : StateM Nat (Array Match) := do
  let g := v.graph
  let patterns := if usePatterns then g.patterns.getD q [] else [[]]
  let .forall base _ := g.nodes[q]!.op | return #[]
  let (vars, _) := g.variables q
  let mut all := #[]
  let mut seen : Std.HashSet (List Nat) := (g.instances.getD q #[]).foldl (init := {}) fun s i =>
    s.insert (i.terms.map fun t => v.root t + 1)
  for pattern in patterns do
    let has (x : Nat × Srt) : Bool := pattern.any fun t => g.free[t]!.contains x
    -- Variables after the last one that is in the pattern are left to the next instance.
    let count := if pattern.isEmpty then vars.length
      else vars.length - (vars.reverse.takeWhile (!has ·)).length
    let used := vars.take count
    let body := (List.range count).foldl (init := q) fun q _ => g.nodes[q]!.args.headD 0
    let complete_ := used.all has
    let occurs := g.free[body]!.contains
    let mut found ← matchPattern v base count pattern
    unless complete_ do
      let mut completed := []
      for f in found do completed := (← complete v used occurs f) ++ completed
      found := completed
    for f in found do
      let terms := f.toList.map fun t => if t == 0 then none else some (t - 1)
      let key := terms.map fun t => (t.map fun t => v.root t + 1).getD 0
      if seen.contains key then continue
      seen := seen.insert key
      let (x, memo) := (evaluate v base f body).run {}
      modify (· + 1 + memo.size)
      if x.dom.itv.isTrue then continue
      let generation := terms.foldl (fun n t => max n (t.elim 0 (g.generation[·]!))) 0
      -- Without a pattern, there is less reason to think that an instance is useful.
      let generation := if complete_ then generation else generation + 1
      all := all.push { quantifier := q, terms, generation, refutes := x.dom.itv.isFalse }
  return all

end Eremos.Cover
