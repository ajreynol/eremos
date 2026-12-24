import Eremos.Cover.Axioms

/-!
# A problem that grows

The search may talk about terms that the problem does not have: those that an axiom
relates to the others, and instances of quantifiers. It adds them as new nodes, which
changes nothing about the old ones. `Graph` keeps what is known about every node, so that
new ones cost no more than they have to.

Nothing here is proven. The checker computes everything again for the last graph.
-/

namespace Eremos.Cover

/-- Whether an operator is a function whose values the search compares: a declared function,
or one of a datatype. -/
def _root_.Eremos.Op.isFunction : Op → Bool
  | .apply .. | .construct .. | .select .. | .test .. | .quotient | .remainder => true
  | _ => false

/-- Ground nodes that the search looks up by what they are, in order. -/
structure Uses where
  /-- The nodes that each node is an argument of. -/
  all : Array (Array Nat) := #[]
  /-- The functions among these, and the products of terms. -/
  functions : Array (Array Nat) := #[]
  /-- The equations that a node is a side of. -/
  equations : Array (Array Nat) := #[]
  /-- The nodes `ite` that have a node as their condition. -/
  branches : Array (Array Nat) := #[]
  /-- The constants that are integers. -/
  constants : Array Nat := #[]
  /-- The bit-vectors, and the terms with arguments that are bit-vectors. -/
  words : Array Nat := #[]
  /-- The terms of datatypes. -/
  datatypes : Array (Nat × Datatype) := #[]
  /-- The equations between terms of datatypes. -/
  structural : Array Nat := #[]
  /-- The applications of declared functions. -/
  applications : Array Nat := #[]
  /-- The divisions by terms. -/
  divisions : Array Nat := #[]
  /-- Whether there are no products of terms. -/
  linear : Bool := true
deriving Inhabited

/-- Take note of a ground node. `sorts` has the sort of every node up to it, and `product`
says whether it is a product of terms. -/
def Uses.add (u : Uses) (sorts : Array (Option Srt)) (i : Nat) (n : Node) (product : Bool) : Uses :=
  let args := n.args.eraseDups
  let use (a : Array (Array Nat)) (l : List Nat) := l.foldl (fun a t => a.modify t (·.push i)) a
  let isWord (t : Nat) : Bool := sorts[t]! matches some (.word _)
  let u := { u with
    all := use u.all args
    functions := if n.op.isFunction || product then use u.functions args else u.functions
    words := if isWord i || args.any isWord then u.words.push i else u.words
    datatypes := match sorts[i]! with
      | some (.datatype d) => u.datatypes.push (i, d)
      | _ => u.datatypes
    linear := u.linear && !product }
  match n with
  | ⟨.const .., _⟩ => if sorts[i]! matches some .int then { u with constants := u.constants.push i } else u
  | ⟨.apply .., _⟩ => { u with applications := u.applications.push i }
  | ⟨.quotient, _⟩ | ⟨.remainder, _⟩ => { u with divisions := u.divisions.push i }
  | ⟨.eq, [a, _]⟩ =>
    let u := { u with equations := use u.equations args }
    if sorts[a]! matches some (.datatype _) then { u with structural := u.structural.push i } else u
  | ⟨.ite, [c, _, _]⟩ => { u with branches := use u.branches [c] }
  | _ => u

/-- An instance, which is true if the quantifier is, or false if `witness`. -/
structure Made where
  terms : List Nat
  result : Nat
  witness : Bool
deriving Inhabited

structure Graph where
  nodes : Array Node := #[]
  sorts : Array (Option Srt) := #[]
  linears : Array Linear := #[]
  sums : Array Linear := #[]
  polynomials : Array Polynomial := #[]
  free : Array (List (Nat × Srt)) := #[]
  /-- The nodes without variables, in order. In a large problem, most nodes have some, so
  that whatever is done in every round only looks at these. -/
  ground : Array Nat := #[]
  uses : Uses := {}
  /-- Whether there are functions, declared sorts or datatypes. -/
  functional : Bool := false
  /-- Whether the search has to know which terms are equal to a node: those of declared sorts
  and datatypes, the arguments of functions and products, and what is compared with these. -/
  member : Array Bool := #[]
  /-- The members, in the order in which they became that. -/
  joined : Array Nat := #[]
  /-- The nodes that are members if this one is: the other side of an equation, and the
  branches of an `ite`. -/
  linked : Array (List Nat) := #[]
  /-- The greatest number that occurs. -/
  greatest : Nat := 1
  /-- The first node with the same operator. -/
  head : Array Nat := #[]
  /-- How many instances led to a node, one after the other. -/
  generation : Array Nat := #[]
  index : Index := {}
  heads : Std.HashMap Op Nat := {}
  /-- A node for each product of terms that has one. -/
  products : Std.HashMap Monomial Nat := {}
  /-- Patterns of quantifiers, as in `Problem`. -/
  patterns : Std.HashMap Nat (List (List Nat)) := {}
  /-- The generation of nodes that are added. -/
  current : Nat := 0
  /-- The instances of each quantifier. -/
  instances : Std.HashMap Nat (Array Made) := {}
  /-- Equations to split on, although the problem does not have them. -/
  shared : Std.HashSet Nat := {}
deriving Inhabited

abbrev GraphM := StateM Graph

namespace Graph

@[inline] def isOpen (g : Graph) (i : Nat) : Bool := !g.free[i]!.isEmpty

/-- The ground nodes from `start` on. -/
def groundFrom (g : Graph) (start : Nat) : Array Nat := Id.run do
  let mut first := g.ground.size
  while first > 0 && g.ground[first - 1]! ≥ start do first := first - 1
  return g.ground.extract first g.ground.size

/-- Make nodes members, with all that are linked to them. -/
partial def addMembers : List Nat → Graph → Graph
  | [], g => g
  | i :: rest, g =>
    if g.member[i]! then addMembers rest g
    else addMembers (g.linked[i]! ++ rest) { g with
      member := g.member.set! i true, joined := g.joined.push i }

/-- Take note of what makes a new node or its arguments members. -/
def enroll (g : Graph) (i : Nat) (n : Node) (product : Bool) : Graph :=
  let g := { g with member := g.member.push false, linked := g.linked.push [] }
  let link (g : Graph) (all : List Nat) : Graph :=
    let g := { g with linked := all.foldl (fun l a => l.modify a (all ++ ·)) g.linked }
    if all.any (g.member[·]!) then g.addMembers all else g
  let g := match n with
    | ⟨.eq, [a, b]⟩ => link g [a, b]
    | ⟨.ite, [_, a, b]⟩ => link g [i, a, b]
    | _ => g
  if n.op.isFunction then { g with functional := true }.addMembers (i :: n.args)
  else if n.op == .distinct then { g with functional := true }.addMembers n.args
  else if g.sorts[i]! matches some (.declared _) | some (.datatype _) then
    { g with functional := true }.addMembers [i]
  else if product then g.addMembers (i :: n.args)
  else g

def push (g : Graph) (n : Node) : Graph :=
  let i := g.nodes.size
  let linear := n.linear (fun a => g.linears.getD a (.term a)) i
  let sum := n.sum (fun a => if a == i then linear else g.linears.getD a (.term a))
    (fun a => g.sums.getD a (.term a)) i
  let polynomial := n.polynomial (fun a => g.polynomials.getD a (.term a)) i
  let srt := Problem.lift n.op.sort (n.args.map fun a => g.sorts.getD a none)
  let free := n.op.free (n.args.map fun a => g.free.getD a [])
  let head := g.heads.getD n.op i
  let products := match n.op, polynomial with
    | .mul, [(product, 1)] => g.products.insertIfNew product i
    | _, _ => g.products
  let greatest := match n.op with
    | .int k | .div k | .mod k => max g.greatest k.natAbs
    | _ => g.greatest
  let ground := if free.isEmpty then g.ground.push i else g.ground
  let g := { g with
    nodes := g.nodes.push n, sorts := g.sorts.push srt, linears := g.linears.push linear
    sums := g.sums.push sum, polynomials := g.polynomials.push polynomial
    free := g.free.push free, ground, greatest, head := g.head.push head
    generation := g.generation.push g.current
    index := g.index.insertIfNew n i, heads := g.heads.insertIfNew n.op i, products }
  let product := n.op matches .mul && linear == .term i
  let g := g.enroll i n product
  -- Take this out of the graph, so that it is updated in place.
  let u := g.uses
  let g := { g with uses := {} }
  let u := { u with
    all := u.all.push #[], functions := u.functions.push #[]
    equations := u.equations.push #[], branches := u.branches.push #[] }
  { g with uses := if free.isEmpty then u.add g.sorts i n product else u }

/-- Whether a node is a product of terms that are not constant. -/
def isProduct (g : Graph) (i : Nat) : Bool := g.nodes[i]!.op matches .mul && g.linears[i]! == .term i

/-- The index of a node, which is added if it is not there. -/
def add (n : Node) : GraphM Nat := modifyGet fun g =>
  match g.index[n]? with
  | some i => (i, g)
  | none => (g.nodes.size, g.push n)

def ofProblem (p : Problem) : Graph :=
  { p.nodes.foldl push {} with
    patterns := p.patterns.foldr (init := {}) fun (q, ts) m => m.insert q (ts :: m.getD q []) }

/-! ## Terms for axioms -/

/-- Add an expression as a term of integers. -/
def addLinear (x : Linear) : GraphM Nat := do
  let mut sum ← add ⟨.int x.const, []⟩
  let mut empty := x.const == 0
  for (t, c) in x.terms do
    let n ← if (← get).sorts.getD t none matches some (.word _) then add ⟨.wordToInt, [t]⟩ else pure t
    let m ← if c == 1 then pure n else do add ⟨.mul, [← add ⟨.int c, []⟩, n]⟩
    sum ← if empty then pure m else add ⟨.add, [sum, m]⟩
    empty := false
  return sum

/-- Add a product of terms, unless there is one in any order. -/
def addMonomial : Monomial → GraphM Nat
  | [] => add ⟨.int 1, []⟩
  | t :: ts => do
    let mut product := t
    let mut m := [t]
    for t in ts do
      m := m ++ [t]
      match (← get).products[m]? with
      | some i => product := i
      | none =>
        product ← add ⟨.mul, [product, t]⟩
        let i := product
        modify fun g => { g with products := g.products.insert m i }
    return product

/-- Add a polynomial as a sum of products, and say that the node `i` equals it. -/
def addPolynomial (i : Nat) (x : Polynomial) : GraphM Unit := do
  let mut sum : Linear := {}
  for (m, c) in x do
    if m.isEmpty then sum := sum.add { const := c }
    else sum := sum.add ((Linear.term (← addMonomial m)).scale c)
  if sum != .term i then
    let _ ← add ⟨.eq, [i, ← addLinear sum]⟩

/-- Relate a product to products of the same terms in another order, and to those of the
summands if it has sums as factors. -/
def relateProduct (i : Nat) : GraphM Unit := do
  let g ← get
  if g.linears[i]! == .term i && g.polynomials[i]! != .term i then
    addPolynomial i g.polynomials[i]!

/-- Whether a node is a sum of its arguments modulo `2 ^ w`. -/
def isSum : Op → Bool
  | .wordUnary _ _ | .wordBinary .add _ | .wordBinary .mul _ | .wordBinary .shl _ => true
  | _ => false

/-- Add `a mod k`, with the terms that its axiom needs. -/
def addMod (k : Int) (a : Nat) : GraphM Nat := do
  let r ← add ⟨.mod k, [a]⟩
  let q ← add ⟨.div k, [a]⟩
  let t ← add ⟨.mul, [← add ⟨.int (-k), []⟩, q]⟩
  let _ ← add ⟨.eq, [r, ← add ⟨.add, [a, t]⟩]⟩
  return r

/-- Add the terms that the axioms about `a` divided by `b` need. -/
def addDivision (a b : Nat) : GraphM Unit := do
  match (← get).nodes[b]! with
  | ⟨.int k, _⟩ =>
    if k = 0 then return
    let r ← addMod k a
    let _ ← add ⟨.eq, [← add ⟨.quotient, [a, b]⟩, ← add ⟨.div k, [a]⟩]⟩
    let _ ← add ⟨.eq, [← add ⟨.remainder, [a, b]⟩, r]⟩
  | _ =>
    let r ← add ⟨.remainder, [a, b]⟩
    let t ← add ⟨.mul, [b, ← add ⟨.quotient, [a, b]⟩]⟩
    relateProduct t
    let _ ← add ⟨.eq, [a, ← add ⟨.add, [t, r]⟩]⟩
    let _ ← add ⟨.le, [b, r]⟩
    let _ ← add ⟨.le, [← add ⟨.int 0, []⟩, ← add ⟨.add, [b, r]⟩]⟩

/-- Add what the constructor with index `c` builds from the fields of a term, and the
equation that says that it is the term. -/
def unfold (d : Datatype) (c x : Nat) : GraphM Unit := do
  let fields ← (List.range ((d.fields c).getD []).length).mapM fun k => add ⟨.select d c k, [x]⟩
  let _ ← add ⟨.eq, [x, ← add ⟨.construct d c, fields⟩]⟩

/-- Add the terms that the axioms need for the nodes from `start` on. -/
def addTerms (start : Nat) : GraphM Unit := do
  let g ← get
  let stop := g.nodes.size
  -- Whether a node is used by something that is not a sum.
  let used := g.nodes.foldl (start := start) (init := Array.replicate stop false) fun used n =>
    if isSum n.op then used else n.args.foldl (·.set! · true) used
  for i in [start:stop] do
    let g ← get
    if g.isOpen i then continue
    match g.nodes[i]! with
    | ⟨.eq, [a, b]⟩ =>
      match g.sorts[a]! with
      | some .int => let _ ← add ⟨.le, [a, b]⟩; let _ ← add ⟨.le, [b, a]⟩
      | some (.word w) =>
        let _ ← add ⟨.wordLt, [a, b]⟩
        let _ ← add ⟨.wordLt, [b, a]⟩
        let _ ← add ⟨.wordBinary .xor w, [a, b]⟩
      | _ => pure ()
    | ⟨.mod k, [a]⟩ => let _ ← addMod k a
    | ⟨.quotient, [a, b]⟩ | ⟨.remainder, [a, b]⟩ => addDivision a b
    | ⟨.mul, _⟩ => relateProduct i
    | ⟨op, _⟩ =>
      if let some (.word w) := g.sorts[i]! then
        let x := g.sums[i]!
        if isSum op && used[i]! && x != .term i && x != g.linears[i]! then
          let m ← addMod (2 ^ w : Nat) (← addLinear x)
          let _ ← add ⟨.eq, [← add ⟨.wordToInt, [i]⟩, m]⟩

/-- The axioms about the nodes from `start` on. `p` has the nodes of the graph. -/
def axioms (g : Graph) (p : Problem) (start : Nat) : Array (Cover × Axiom) :=
  let t : Tables := {
    sorts := g.sorts, linears := g.linears, sums := g.sums, polynomials := g.polynomials
    free := g.free }
  (Array.range' start (g.nodes.size - start)).flatMap fun i =>
    if g.isOpen i then #[]
    else ((axiomsOf p t g.index i g.nodes[i]!).map ((·, .node i))).toArray

/-! ## Instances -/

/-- What nodes became, by their indices and in the order in which that was found. -/
structure Substituted where
  done : Std.HashMap Nat Nat := {}
  pairs : Array (Nat × Nat) := #[]

/-- Put terms for variables. -/
partial def substitute (env : Env) (a : Nat) : StateT Substituted GraphM Nat := do
  if let some b := (← get).done[a]? then return b
  let g ← getThe Graph
  let n := g.nodes[a]!
  let b ←
    if g.free[a]!.all fun v => (env.lookup v).isNone then pure a
    else if let .var l s := n.op then pure ((env.lookup (l, s)).getD a)
    else
      let args ← n.args.mapM (substitute env)
      liftM (add ⟨n.op, args⟩)
  modify fun s => { done := s.done.insert a b, pairs := s.pairs.push (a, b) }
  return b

/-- Put terms for the first variables of a quantifier. Quantifiers inside keep their
patterns. -/
def instantiate (q : Nat) (terms : List Nat) : GraphM Instance := do
  let g ← get
  let (body, env) := terms.foldl (init := (q, [])) fun (q, env) t =>
    match g.nodes[q]! with
    | ⟨.forall l s, [body]⟩ => (body, ((l, s), t) :: env)
    | _ => (q, env)
  let (result, s) ← (substitute env body).run {}
  let mut later := s
  for (a, b) in s.pairs do
    if a != b then
      -- This does not use `g`, which would keep the arrays shared while nodes are added.
      if let some patterns := (← getThe Graph).patterns[a]? then
        let mut new := []
        for ts in patterns do
          let (ts, s) ← (ts.mapM (substitute env)).run later
          later := s
          new := ts :: new
        let found := new.reverse
        modify fun g => { g with patterns := g.patterns.insertIfNew b found }
  return { quantifier := q, terms, result, pairs := s.pairs.toList }

/-- A term of a sort, for when it does not matter which. -/
def anyOf (s : Srt) : GraphM Nat := do
  match s with
  | .bool => add ⟨.bool true, []⟩
  | .int => add ⟨.int 0, []⟩
  | .word w => add ⟨.word w 0, []⟩
  | .declared _ | .datatype _ => add ⟨.witness 0 s, [← add ⟨.bool true, []⟩]⟩

/-- Instances that show that a quantifier is false, for all of its variables. -/
partial def refute (q : Nat) : GraphM (List Instance) := do
  match (← get).nodes[q]! with
  | ⟨.forall l s, [body]⟩ =>
    let i ← instantiate q [← add ⟨.witness l s, [body]⟩]
    return i :: (← refute i.result)
  | _ => return []

/-! ## Patterns -/

/-- The variables of a quantifier, and of the ones directly inside, with what is left. -/
partial def variables (g : Graph) (q : Nat) : List (Nat × Srt) × Nat :=
  match g.nodes[q]! with
  | ⟨.forall l s, [body]⟩ => let (vars, rest) := g.variables body; ((l, s) :: vars, rest)
  | _ => ([], q)

/-- The nodes below a node, arguments first. -/
partial def below (g : Graph) (a : Nat) : Array Nat :=
  let rec go (a : Nat) (s : Std.HashSet Nat × Array Nat) : Std.HashSet Nat × Array Nat :=
    if s.1.contains a then s
    else
      let (seen, order) := g.nodes[a]!.args.foldl (fun s b => go b s) (s.1.insert a, s.2)
      (seen, order.push a)
  (go a ({}, #[])).2

/-- Choose patterns for a quantifier that has none: applications of functions with all of
its variables, and if there are none, several that have as many as possible together. -/
def choosePatterns (g : Graph) (q : Nat) : List (List Nat) := Id.run do
  let (vars, body) := g.variables q
  let mut found := []
  -- Nodes with a pattern inside.
  let mut inside : Std.HashSet Nat := {}
  let mut parts := []
  for a in g.below body do
    let n := g.nodes[a]!
    let free := g.free[a]!
    if n.args.any inside.contains then inside := inside.insert a
    else if n.op matches .apply .. | .construct .. | .select .. then
      if free.isEmpty || !free.all vars.contains then continue
      if vars.all free.contains then
        found := [a] :: found
        inside := inside.insert a
      else parts := (a, free) :: parts
  if !found.isEmpty then return found.reverse
  let mut left := vars
  let mut pattern := []
  for (a, free) in parts do
    if left.any free.contains then
      pattern := a :: pattern
      left := left.filter (!free.contains ·)
  return [pattern]

end Graph

end Eremos.Cover
