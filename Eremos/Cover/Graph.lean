import Eremos.Cover.Strategy
import Eremos.Cover.Axioms
import Eremos.WordRules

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
one of a datatype, of arrays or of strings. -/
def _root_.Eremos.Op.isFunction : Op → Bool
  | .apply .. | .construct .. | .select .. | .test .. | .quotient | .remainder | .realDiv => true
  | .read | .write | .difference => true
  | .singleton | .setOp _ | .member | .isSingleton _ => true
  | .text f => f.params != []
  | _ => false

/-- Ground nodes that the search looks up by what they are, in order. -/
structure Uses where
  /-- The nodes that each node is an argument of, without those that no rule is about. -/
  ruled : Array (Array Nat) := #[]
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
  /-- What compares terms of datatypes: equations and `distinct`. -/
  structural : Array Nat := #[]
  /-- The nodes `distinct`. -/
  distincts : Array Nat := #[]
  /-- The applications of declared functions, and the nodes that read arrays. -/
  applications : Array Nat := #[]
  /-- The nodes that read arrays, those that write them, and the equations between arrays. -/
  reads : Array Nat := #[]
  writes : Array Nat := #[]
  arrays : Array Nat := #[]
  /-- The nodes that say whether something is in a set, and the operators that give sets. An equation
  between sets is in `arrays`. -/
  members : Array Nat := #[]
  sets : Array Nat := #[]
  /-- The nodes that say whether a set has one element. -/
  singletons : Array Nat := #[]
  /-- The divisions by terms. -/
  divisions : Array Nat := #[]
  /-- The shifts by terms. -/
  shifts : Array Nat := #[]
  /-- Whether there are no products of terms. -/
  linear : Bool := true
deriving Inhabited

/-- Whether no rule says anything about the nodes with an operator, because of it or of the sort.
What is known of them comes from other nodes. -/
def quiet (op : Op) (sort : Option Srt) : Bool :=
  op matches .const .. | .apply .. | .forall .. | .witness .. | .read | .write | .difference |
    .emptySet _ | .singleton | .setOp _ | .member | .isSingleton _ &&
    !(sort matches some (.word _))

/-- Whether an operator computes a number or a bit-vector in a way that no sum describes. -/
def isIndirect (op : Op) : Bool :=
  op matches .div _ | .mod _ | .quotient | .remainder | .wordUnary .. | .wordBinary .. | .concat _ |
    .extract .. | .zeroExtend _ | .signExtend .. | .wordToInt | .intToWord _

/-- Take note of a ground node. `sorts` has the sort of every node up to it, `product` says
whether it is a product of terms, `shift` whether it is a shift by a term, and `congruent` whether
equal arguments are looked for as for a function. -/
def Uses.add (u : Uses) (sorts : Array (Option Srt)) (i : Nat) (n : Node)
    (product shift congruent : Bool) : Uses :=
  let args := n.args.eraseDups
  let use (a : Array (Array Nat)) (l : List Nat) := l.foldl (fun a t => a.modify t (·.push i)) a
  let isWord (t : Nat) : Bool := sorts[t]! matches some (.word _)
  -- Choose before the update. With a choice inside, the array would be copied each time.
  let ruled := if quiet n.op sorts[i]! then [] else args
  let u := { u with
    ruled := use u.ruled ruled
    functions := if congruent then use u.functions args else u.functions
    words := if isWord i || args.any isWord then u.words.push i else u.words
    datatypes := match sorts[i]! with
      | some (.datatype d) => u.datatypes.push (i, d)
      | _ => u.datatypes
    shifts := if shift then u.shifts.push i else u.shifts
    linear := u.linear && !product }
  match n with
  | ⟨.const .., _⟩ => if sorts[i]! matches some .int then { u with constants := u.constants.push i } else u
  | ⟨.apply .., _⟩ => { u with applications := u.applications.push i }
  | ⟨.read, _⟩ => { u with applications := u.applications.push i, reads := u.reads.push i }
  | ⟨.write, _⟩ => { u with writes := u.writes.push i }
  | ⟨.member, _⟩ => { u with applications := u.applications.push i, members := u.members.push i }
  | ⟨.emptySet _, _⟩ | ⟨.singleton, _⟩ | ⟨.setOp _, _⟩ => { u with sets := u.sets.push i }
  | ⟨.isSingleton _, _⟩ => { u with singletons := u.singletons.push i }
  | ⟨.quotient, _⟩ | ⟨.remainder, _⟩ => { u with divisions := u.divisions.push i }
  | ⟨.eq, [a, _]⟩ =>
    let u := { u with equations := use u.equations args }
    match sorts[a]! with
    | some (.datatype _) => { u with structural := u.structural.push i }
    | some (.array ..) | some (.set _) => { u with arrays := u.arrays.push i }
    | _ => u
  | ⟨.distinct, a :: _⟩ =>
    let u := { u with distincts := u.distincts.push i }
    if sorts[a]! matches some (.datatype _) then { u with structural := u.structural.push i } else u
  | ⟨.ite, [c, _, _]⟩ => { u with branches := use u.branches [c] }
  | _ => u

/-- An instance, which is true if the quantifier is, or false if `witness`. -/
structure Made where
  terms : List Nat
  result : Nat
  witness : Bool
deriving Inhabited

/-- A node that matters wherever another one does. -/
structure Wanted where
  because : Nat
  node : Nat
  /-- It does not matter if the other one has this value. -/
  exception : Option Bool := none
deriving Inhabited

/-- What the bit of a term at a position depends on. -/
structure Bit where
  term : Nat
  position : Nat
  /-- Comparisons of positions that have to be known first. -/
  tests : List Nat := []
  /-- The bits that it depends on, if the test, if any, has this value. -/
  parts : List Nat := []
  guard : Option (Nat × Bool) := none
  /-- Bits that matter in any case. -/
  also : List Nat := []
deriving Inhabited

/-- What a term of a pattern, or an argument of one, has to equal. -/
inductive Place where
  /-- What this slot has. There is one for each variable, and for each term inside of the
  pattern. -/
  | slot (i : Nat)
  /-- This term, which has no variables. -/
  | ground (t : Nat)
deriving Inhabited

/-- A term of a pattern that has an operator and variables. -/
structure Atom where
  /-- The first node with the operator. -/
  head : Nat
  /-- The term itself, and then its arguments. -/
  places : Array Place
deriving Inhabited

/-- An argument in what a quantifier says. -/
inductive Arg where
  /-- What a variable stands for. -/
  | var (i : Nat)
  /-- This term, which has no variables. -/
  | ground (t : Nat)
  /-- The part with this number. -/
  | part (i : Nat)
deriving Inhabited

/-- A term with variables in what a quantifier says. -/
structure Part where
  op : Op
  /-- The first node with the operator. -/
  head : Nat
  args : List Arg
deriving Inhabited

/-- How to look for instances with one pattern. -/
structure Plan where
  pattern : List Nat
  /-- The terms in the pattern. A match is an application for each that agree. -/
  atoms : Array Atom
  slots : Nat
  /-- The variables that get a term. Those after the last one that is in the pattern are left to
  the next instance. -/
  vars : List (Nat × Srt)
  /-- What is left without these variables. -/
  body : Nat
  /-- The level of the first one. -/
  base : Nat
  /-- Whether the pattern has all of them. -/
  complete : Bool
deriving Inhabited

structure Graph where
  nodes : Array Node := #[]
  sorts : Array (Option Srt) := #[]
  linears : Array Linear := #[]
  quotients : Array Quotient := #[]
  sums : Array Linear := #[]
  /-- The bits that a bit-vector can have, if that is known (`Node.mask`). -/
  masks : Array (Option Nat) := #[]
  polynomials : Array Polynomial := #[]
  free : Array (List (Nat × Srt)) := #[]
  /-- The nodes without variables, in order. In a large problem, most nodes have some, so
  that whatever is done in every round only looks at these. -/
  ground : Array Nat := #[]
  uses : Uses := {}
  /-- Whether there are functions, declared sorts, datatypes or strings. -/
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
  /-- Real terms as polynomials (`fraction`), where that was needed. -/
  fractions : Std.HashMap Nat Fraction := {}
  /-- The node for each product of real terms, and these products in order. -/
  monomials : Std.HashMap Monomial Nat := {}
  powers : Array (Nat × Monomial) := #[]
  /-- Whether to add all products of a low degree (`completePowers`), and those that only this
  needed. -/
  completes : Bool := false
  completed : Std.HashSet Nat := {}
  /-- The products that are sums of these, or another node for one. -/
  flats : Std.HashSet Nat := {}
  /-- Patterns of quantifiers, as in `Problem`. -/
  patterns : Std.HashMap Nat (List (List Nat)) := {}
  plans : Std.HashMap Nat (List Plan) := {}
  /-- The first applications of the declared functions that have an argument that is a number, or a
  value that can contain one. -/
  numeric : Array Nat := #[]
  /-- The generation of nodes that are added. -/
  current : Nat := 0
  /-- The instances of each quantifier. -/
  instances : Std.HashMap Nat (Array Made) := {}
  /-- What constants are equal to in a part of the problem (`definitionsOf`), and terms with that put in. -/
  definitions : Std.HashMap Nat Nat := {}
  expanded : Std.HashMap Nat Nat := {}
  /-- Equations to split on, although the problem does not have them. -/
  shared : Std.HashSet Nat := {}
  /-- What the search knows of each node that stands for a bit at a position. -/
  bits : Std.HashMap Nat Bit := {}
  /-- The positions at which there is a node for a bit of a term, and these nodes. -/
  positions : Std.HashMap Nat (List (Nat × Nat)) := {}
  /-- The nodes for bits, and the equations of positions, that nothing else has made. -/
  synthetic : Std.HashSet Nat := {}
  /-- The bits that were asked for, each with the node that it was asked for. -/
  roots : Array (Nat × Nat) := #[]
  /-- What the search has asked for. -/
  asked : Std.HashSet (Nat × Nat) := {}
  /-- Sums that the search splits on. The simplex has to know their domains. -/
  splits : Array Nat := #[]
  /-- For the node of a bit, equations and the nodes of the bits that are the same because of
  them. -/
  same : Std.HashMap Nat (List (Nat × Nat)) := {}
  /-- Equations that decide about the bits of a sum, with the sum. -/
  overlaps : Std.HashMap Nat Nat := {}
  /-- What says where the sides of a comparison differ, with the comparison. -/
  compared : Std.HashMap Nat Nat := {}
  /-- Terms for sums that are positions. -/
  sumsOf : Std.HashMap Linear Nat := {}
  /-- For each node that writes an array, the indices for which there is a node that says whether the
  element there is as before, and these nodes. -/
  kept : Std.HashMap Nat (List (Nat × Nat)) := {}
  /-- Nodes that matter because of others, where that is new. -/
  wanted : Array Wanted := #[]
  /-- Axioms that are new, about positions and about terms that were there before. -/
  pending : Array Axiom := #[]
  /-- The model that is given, if the search is about that one. -/
  model : Option Model := none
  /-- The values of the nodes there, where they can be computed. -/
  values : Array (Option Val) := #[]
  /-- The first ground node with each value of a declared sort, and each array. -/
  elements : Std.HashMap Val Nat := {}
  /-- The values of declared sorts that were compared with each other. -/
  told : Std.HashMap Srt (List Nat) := {}
  /-- For an application, the nodes that say whether its arguments are those of a row. -/
  tests : Std.HashMap Nat (List Nat) := {}
  /-- For a term of a declared sort with finitely many values, the equations with each of them. -/
  choices : Std.HashMap Nat (List Nat) := {}
  /-- The lengths of strings, as in `Problem.lengths`. -/
  lengths : Array (Option Linear) := #[]
  /-- The nodes that compare integers, by what they say is not negative, and how many nodes were looked
  at for this. -/
  inequalities : Std.HashMap Linear Nat := {}
  compares : Nat := 0
  /-- The strings and the operators on them for which there are axioms. -/
  defined : Std.HashSet Nat := {}
  /-- The nodes whose operator is explained by what it gives for a shorter string. -/
  unfolded : Std.HashSet Nat := {}
  /-- For a node that only matters after an occurrence, the index of that and the node that it explains. -/
  after : Std.HashMap Nat (Nat × Nat) := {}
  /-- The axioms about strings that were added, by what they are about, and their covers. -/
  said : Std.HashSet String := {}
  clauses : Array (Cover × Axiom) := #[]
  /-- How many of these the search has. -/
  stated : Nat := 0
  /-- What to put for the variables of quantifiers, if a game has found that out. -/
  strategy : Option Game.Strategy := none
  /-- For a quantifier in an instance, the one of the problem that it is from, and the terms for the
  variables that are bound further out there. This is only kept if there is a strategy. -/
  originals : Std.HashMap Nat (Nat × Env) := {}
  /-- What the strategy was asked for. -/
  chosen : Std.HashSet (Nat × List Game.Choice) := {}
  /-- Whether nothing is proven from this graph. Then a new constant shows that a quantifier is
  false. -/
  loose : Bool := false
deriving Inhabited

abbrev GraphM := StateM Graph

namespace Graph

@[inline] def isOpen (g : Graph) (i : Nat) : Bool := !g.free[i]!.isEmpty

/-- The value of a node in the model that is given. -/
@[inline] def value (g : Graph) (i : Nat) : Option Val :=
  if g.model.isSome then g.values[i]! else none

/-- Take note of the value of the last node. -/
def evaluateLast (g : Graph) (n : Node) : Graph :=
  match g.model with
  | none => g
  | some m =>
    let i := g.nodes.size - 1
    -- A constant that is new here stands for any value.
    let isNew := match n.op with
      | .const x s => g.loose && !m.tables.contains ⟨x, [], s⟩
      | _ => false
    let v := if isNew then none else Problem.lift (n.op.eval m) (n.args.map fun a => g.values[a]!)
    let g := { g with values := g.values.push v }
    match v with
    | some v =>
      if g.isOpen i || !(v matches .element .. | .array .. | .updated .. | .set _) then g
      else { g with elements := g.elements.insertIfNew v i }
    | none => g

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

/-- Take note of what makes a new node or its arguments members. `indirect` says whether it is a product of
terms, or another operator that no sum describes. -/
def enroll (g : Graph) (i : Nat) (n : Node) (indirect : Bool) : Graph :=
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
  else if g.sorts[i]! matches some .string | some (.declared _) | some (.datatype _) | some (.array ..) |
      some (.set _) then
    { g with functional := true }.addMembers [i]
  else if indirect then g.addMembers (i :: n.args)
  else g

def push (g : Graph) (n : Node) : Graph :=
  let i := g.nodes.size
  let literal (a : Nat) : Option Nat := Node.word? g.nodes[a]?
  let mask := n.mask literal (g.masks.getD · none)
  let linear := n.linear literal (g.masks.getD · none) (fun a => g.linears.getD a (.term a)) i
  let sum := n.sum (fun a => if a == i then linear else g.linears.getD a (.term a))
    (fun a => g.sums.getD a (.term a)) i
  let quotient := n.quotient g.sorts (fun a => g.linears.getD a (.term a))
    (fun a => g.quotients.getD a (.term a)) i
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
    masks := g.masks.push mask
    quotients := g.quotients.push quotient, sums := g.sums.push sum, polynomials := g.polynomials.push polynomial
    free := g.free.push free, ground, greatest, head := g.head.push head
    generation := g.generation.push g.current
    index := g.index.insertIfNew n i, heads := g.heads.insertIfNew n.op i, products }
  let g := g.evaluateLast n
  -- All nodes that read arrays have the same operator, and so have those about members of sets.
  let numeric := head == i && (n.op == .read || n.op == .member || n.op matches .apply .. && n.args.any fun a =>
    g.sorts[a]! matches some .int | some .real | some (.word _) | some (.datatype _))
  let g := if numeric then { g with numeric := g.numeric.push i } else g
  let product := n.op matches .mul && linear == .term i
  let indirect := product || isIndirect n.op && linear == .term i && sum == .term i
  let g := g.enroll i n indirect
  -- Take this out of the graph, so that it is updated in place.
  let u := g.uses
  let g := { g with uses := {} }
  let u := { u with
    ruled := u.ruled.push #[], functions := u.functions.push #[]
    equations := u.equations.push #[], branches := u.branches.push #[] }
  let shift := match n with
    | ⟨.wordBinary .shl _, [_, o]⟩ | ⟨.wordBinary .lshr _, [_, o]⟩ =>
      !g.linears[o]!.terms.isEmpty
    | _ => false
  { g with uses := if free.isEmpty then u.add g.sorts i n product shift (n.op.isFunction || indirect) else u }

/-- The equation between two terms, if there is one. -/
def equation (g : Graph) (a b : Nat) : Option Nat :=
  g.index[(⟨.eq, [a, b]⟩ : Node)]? <|> g.index[(⟨.eq, [b, a]⟩ : Node)]?

/-- Whether a node equals another one with the same operator if their arguments are equal, and nothing else
says so: it applies a function, or it is a product of terms or another operator that no sum describes. -/
def isCongruent (g : Graph) (i : Nat) : Bool :=
  let op := g.nodes[i]!.op
  op.isFunction || (op matches .mul || isIndirect op && g.sums[i]! == .term i) && g.linears[i]! == .term i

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

/-- Add a sum of multiples of numbers, divided by `d`, as a real term. -/
def addQuotient (const : Int) (terms : List (Nat × Int)) (d : Int) : GraphM Nat := do
  let mut sum ← add ⟨.real (const / d), []⟩
  let mut empty := const == 0
  for (t, c) in terms do
    let n ← match (← get).sorts.getD t none with
      | some .real => pure t
      | some (.word _) => do add ⟨.toReal, [← add ⟨.wordToInt, [t]⟩]⟩
      | _ => add ⟨.toReal, [t]⟩
    let m ← if c == d then pure n else do add ⟨.realMul, [← add ⟨.real (c / d), []⟩, n]⟩
    sum ← if empty then pure m else add ⟨.realAdd, [sum, m]⟩
    empty := false
  return sum

/-- The term that `addLinear` gives for an expression over integers, if it is there. -/
def linear? (g : Graph) (x : Linear) : Option Nat := do
  let find (n : Node) : Option Nat := g.index[n]?
  let mut sum ← find ⟨.int x.const, []⟩
  let mut empty := x.const == 0
  for (t, c) in x.terms do
    let m ← if c == 1 then some t else do find ⟨.mul, [← find ⟨.int c, []⟩, t]⟩
    sum ← if empty then some m else find ⟨.add, [sum, m]⟩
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

/-- A term as a polynomial, as in `Problem.fractions`. -/
partial def fraction (g : Graph) (i : Nat) : Fraction :=
  match g.fractions[i]? with
  | some x => x
  | none => g.nodes[i]!.fraction g.sorts (g.polynomials[·]!) g.fraction i

/-- The node for a product of terms, if there is one. -/
def monomial? (g : Graph) (m : Monomial) : Option Nat :=
  match m with
  | [t] => some t
  | _ => g.monomials[m]? <|> g.products[m]?

/-- A polynomial as a sum of nodes, if there is one for each product. -/
def linearOf (g : Graph) (x : Polynomial) : Option Linear := do
  let mut const := 0
  let mut terms := []
  for (m, a) in x do
    if m.isEmpty then const := a else terms := (← g.monomial? m, a) :: terms
  return { const, terms := terms.mergeSort fun s t => s.1 ≤ t.1 }

/-- An expression as one over single terms and the nodes for their products. -/
def flatten (g : Graph) (x : Quotient) : Quotient :=
  if g.flats.isEmpty || !x.sum.terms.any fun (t, _) => g.flats.contains t then x
  else
    let y := x.sum.substitute g.fraction
    match g.linearOf y.sum with
    | some sum => { sum, den := x.den * y.den }
    | none => x

/-- The same without the denominator, for an expression that is compared with `0`. -/
def flattenSum (g : Graph) (x : Linear) : Linear := (g.flatten { sum := x }).sum

/-- With more products than this, those that only divide others are left out. -/
def maxDivisors : Nat := 200

/-- Add a product of real terms, and products that divide it. -/
partial def addPower (m : Monomial) : GraphM Nat := do
  if let some i := (← get).monomial? m then return i
  let real (t : Nat) : GraphM Nat := do
    if (← get).sorts[t]! == some .real then return t else add ⟨.toReal, [t]⟩
  let first ← real (← addPower m.dropLast)
  let i ← add ⟨.realMul, [first, ← real (m.getLastD 0)]⟩
  modify fun g => { g with monomials := g.monomials.insert m i, powers := g.powers.push (i, m) }
  addDivisors m
  return i
where
  addDivisors (m : Monomial) : GraphM Unit := do
    if m.length > 2 then
      for t in m.eraseDups do
        if (← get).powers.size < maxDivisors then let _ ← addPower (m.erase t)

/-- With more products than this, those that no term has are left out. -/
def maxCompleted : Nat := 60

/-- All products of `n` of these terms or less, without the empty one. -/
def productsOf (terms : List Nat) (n : Nat) : List Monomial :=
  (List.range n).foldl (init := ([], [[]])) (fun (all, last) _ =>
    -- Each factor is at least the last one, so that every product comes once.
    let next := last.flatMap fun (m : Monomial) =>
      (terms.filter fun t => m.getLast?.all (· ≤ t)).map (m ++ [·])
    (all ++ next, next)) |>.1

/-- Add all products of the factors up to a degree, if they are not many. The product of two
inequalities can have some that are in no term, and cancel out later. -/
def completePowers : GraphM Unit := do
  let powers := (← get).powers
  if powers.isEmpty || !(← get).completes then return
  let old := powers.size
  let factors := ((powers.toList.flatMap (·.2)).eraseDups).mergeSort
  let degree := powers.foldl (fun n (_, m) => max n m.length) 2
  let count (n : Nat) : Nat := Id.run do
    -- The number of products of at most `n` out of `k` factors: `n + k` choose `k`.
    let mut c := 1
    for i in [1:n + 1] do c := c * (factors.length + i) / i
    return c
  for n in [degree + 1, degree, 2].eraseDups do
    if count n ≤ maxCompleted then
      for m in productsOf factors n do
        if m.length ≥ 2 then let _ ← addPower m
      modify fun g => { g with
        completed := g.powers.foldl (start := old) (fun s (i, _) => s.insert i) g.completed }
      return

/-- Relate a product of real terms to the products in its polynomial. -/
def relatePower (i : Nat) : GraphM Unit := do
  -- Do not keep the graph in a variable, since its arrays would be copied.
  unless (← get).quotients[i]! == .term i do return
  let x := (← get).fraction i
  modify fun g => { g with fractions := g.fractions.insert i x }
  match x with
  | ⟨[(m, 1)], 1⟩ =>
    if m.length < 2 then return
    match (← get).monomial? m with
    | some j => if i != j then modify fun g => { g with flats := g.flats.insert i }
    | none =>
      modify fun g => { g with monomials := g.monomials.insert m i, powers := g.powers.push (i, m) }
      let _ ← addPower m.dropLast
      addPower.addDivisors m
  | _ =>
    for (m, _) in x.sum do
      if m.length ≥ 2 then let _ ← addPower m
    modify fun g => { g with flats := g.flats.insert i }

/-- Whether a node is a sum of its arguments modulo `2 ^ w`. -/
def isSum : Op → Bool
  | .wordUnary .not _ | .wordUnary .neg _
  | .wordBinary .add _ | .wordBinary .mul _ | .wordBinary .shl _ => true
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

/-- Take note that the node `n` matters wherever `i` does. -/
def want (i n : Nat) (exception : Option Bool := none) : GraphM Unit :=
  modify fun g => { g with wanted := g.wanted.push { because := i, node := n, exception } }

/-- Say what the element at the index is that `w` writes. -/
def addWritten (w : Nat) : GraphM (List (Cover × Axiom)) := do
  let ⟨.write, [_, i, e]⟩ := (← get).nodes[w]! | return []
  let q ← add ⟨.eq, [← add ⟨.read, [w, i]⟩, e]⟩
  want w q
  return [([(q, .bool true)], .element (.written q))]

/-- Say that the element of `w` at the index `j` is as before if that is not the index that `w`
writes. This matters because of the node `r`. -/
def addKept (w j r : Nat) : GraphM (List (Cover × Axiom)) := do
  let ⟨.write, [a, i, _]⟩ := (← get).nodes[w]! | return []
  let q ← add ⟨.eq, [← add ⟨.read, [w, j]⟩, ← add ⟨.read, [a, j]⟩]⟩
  let c ← match (← get).equation i j with
    | some c => pure c
    | none => add ⟨.eq, [i, j]⟩
  let o ← add ⟨.or, [q, c]⟩
  want r o
  let known := (← get).kept.getD w []
  modify fun g => { g with asked := g.asked.insert (r, o) }
  if known.any (·.1 == j) then return []
  modify fun g => { g with kept := g.kept.insert w ((j, o) :: known) }
  return [([(o, .bool true)], .element (.kept o))]

/-- The node that has the element of an array at an index, or says whether something is in a set. -/
def addElement (a j : Nat) : GraphM Nat := do
  add ⟨if (← get).sorts[a]! matches some (.set _) then .member else .read, [a, j]⟩

/-- Say what being in the set `u` means for `j`, if `u` is what an operator gives. This matters because
of the node `r`. -/
def addMember (u j r : Nat) : GraphM (List (Cover × Axiom)) := do
  let m ← add ⟨.member, [u, j]⟩
  if m != r then want r m
  modify fun g => { g with asked := g.asked.insert (r, m) }
  let known := (← get).kept.getD u []
  if known.any (·.1 == j) then return []
  modify fun g => { g with kept := g.kept.insert u ((j, m) :: known) }
  let parts ← match (← get).nodes[u]! with
    | ⟨.singleton, [y]⟩ =>
      if y == j then pure []
      else match (← get).equation j y with
        | some e => pure [e]
        | none => pure [← add ⟨.eq, [j, y]⟩]
    | ⟨.setOp _, [a, b]⟩ => pure [← add ⟨.member, [a, j]⟩, ← add ⟨.member, [b, j]⟩]
    | _ => pure []
  for n in parts do want m n
  let covers := memberCovers { nodes := (← get).nodes } m parts
  return covers.map (·, .element (.member m parts))

/-- Say that the set in the node `i` has one element if it is the set of a certain element. That is an
element of the set if there is one, so whether the set is empty matters too. -/
def addSingle (i : Nat) : GraphM (List (Cover × Axiom)) := do
  let ⟨.isSingleton s, [a]⟩ := (← get).nodes[i]! | return []
  let z ← add ⟨.emptySet s, []⟩
  if a != z then want i (← add ⟨.eq, [a, z]⟩)
  let d ← add ⟨.difference, [a, z]⟩
  let e ← add ⟨.eq, [a, ← add ⟨.singleton, [d]⟩]⟩
  want i e
  return (sameTruth i e).map (·, .element (.single i e))

/-- Read the array or set `t` at the index where the node `r` reads one that is equal. -/
def addKnown (t r : Nat) : GraphM Unit := do
  let ⟨_, [_, j]⟩ := (← get).nodes[r]! | return
  let n ← addElement t j
  want r n
  modify fun g => { g with asked := g.asked.insert (r, n) }

/-- Say where the arrays or sets in the equation `e` differ if they are not equal. -/
def addDifference (e : Nat) : GraphM (List (Cover × Axiom)) := do
  let ⟨.eq, [a, b]⟩ := (← get).nodes[e]! | return []
  let d ← add ⟨.difference, [a, b]⟩
  let q ← add ⟨.eq, [← addElement a d, ← addElement b d]⟩
  want e q true
  return [([(e, .bool true), (q, .bool false)], .element (.difference e q))]

/-- Add the comparisons that belong to the equation between two terms. -/
def addComparisons (a b : Nat) : GraphM Unit := do
  match (← get).sorts[a]! with
  | some .int => let _ ← add ⟨.le, [a, b]⟩; let _ ← add ⟨.le, [b, a]⟩
  | some .real => let _ ← add ⟨.realLe, [a, b]⟩; let _ ← add ⟨.realLe, [b, a]⟩
  | some (.word w) =>
    let _ ← add ⟨.wordLt, [a, b]⟩
    let _ ← add ⟨.wordLt, [b, a]⟩
    let _ ← add ⟨.wordBinary .xor w, [a, b]⟩
  | _ => pure ()

/-! ### Strings -/

/-- What the axioms about strings use of the nodes. Do not keep this while nodes are added, since the
arrays would be copied. -/
def textTables (g : Graph) : TextTables where
  node := (g.nodes[·]?)
  sort := (g.sorts.getD · none)
  linear i := g.linears.getD i (.term i)
  length := (g.lengths.getD · none)

/-- A node that says `0 ≤ x`, or the opposite. -/
def addAtom (x : Linear) : GraphM Nat := do
  let opposite (x : Linear) : Linear := ({ const := -1 } : Linear).sub x
  modify fun g => Id.run do
    let mut known := g.inequalities
    for i in [g.compares:g.nodes.size] do
      if let some y := Literal.comparison g.textTables i then
        if y.terms.length > 1 && !g.isOpen i then known := known.insertIfNew y i
    return { g with inequalities := known, compares := g.nodes.size }
  let g ← get
  if let some i := g.inequalities[x]? <|> g.inequalities[opposite x]? then return i
  let x := if (x.terms.head?.map (·.2)).any (· < 0) then opposite x else x
  let more : Linear := ⟨max x.const 0, x.terms.filter (0 < ·.2)⟩
  let less : Linear := ⟨max (-x.const) 0, (x.terms.filter (·.2 < 0)).map fun (t, k) => (t, -k)⟩
  add ⟨.le, [← addLinear less, ← addLinear more]⟩

/-- Add an axiom about strings, with the nodes that it needs for inequalities. -/
def say (a : TextAxiom) : GraphM Unit := do
  let name := reprStr a
  if (← get).said.contains name then return
  modify fun g => { g with said := g.said.insert name }
  let clauses := a.clauses (← get).textTables
  let holds : Literal → Bool
    | .nonneg x => x.terms.isEmpty && 0 ≤ x.const
    | .is .. => false
  let mut atoms := []
  for c in clauses do
    unless c.any holds do
      for l in c do
        if let .nonneg x := l then
          if x.terms.length > 1 then atoms := (← addAtom x) :: atoms
  let needed := atoms.eraseDups
  modify fun g =>
    let t := g.textTables
    let covers := clauses.filterMap (·.cover t needed)
    { g with clauses := covers.foldl (fun cs c => cs.push (c, .text a needed)) g.clauses }

/-- The length of a string. There are nodes for the lengths of the parts that it is made of. -/
partial def lengthOf (r : Nat) : GraphM Linear := do
  let g ← get
  if let some x := g.lengths.getD r none then return x
  let n := g.nodes[r]!
  if let ⟨.text .append, [a, b]⟩ := n then
    let _ ← lengthOf a
    let _ ← lengthOf b
  let get (g : Graph) (a : Nat) : Option Linear := g.lengths.getD a none
  let x ← match n.length none (get (← getThe Graph)) with
    | some x => pure x
    | none => return ← name r
  store r x
where
  store (r : Nat) (x : Linear) : GraphM Linear := do
    modify fun g =>
      let missing := g.nodes.size - g.lengths.size
      { g with lengths := (g.lengths ++ Array.replicate missing none).set! r (some x) }
    return x
  name (r : Nat) : GraphM Linear := do store r (.term (← add ⟨.text .length, [r]⟩))

def isText (g : Graph) (i : Nat) : Bool := g.sorts[i]! == some .string

/-- Whether a node is a string, or its operator is about strings. -/
def concernsText (g : Graph) (i : Nat) : Bool := g.isText i || match g.nodes[i]! with
  | ⟨.text _, _⟩ => true
  | ⟨.eq, [a, _]⟩ => g.isText a
  | _ => false

/-- The equation between two terms, which is added if there is none. -/
def addEquation (a b : Nat) : GraphM Nat := do
  match (← get).equation a b with
  | some e => return e
  | none => add ⟨.eq, [a, b]⟩

/-- Say that two arguments of the node `d`, which is `distinct`, are equal if it is false. -/
def addCoincidence (d : Nat) : GraphM Unit := do
  for (a, b) in pairsOf (← get).nodes[d]!.args do want d (← addEquation a b) (exception := some true)
  modify fun g => { g with pending := g.pending.push (.node d) }

/-- The part of `s` from `i` on with the length `n`. -/
def addPart (s : Nat) (i n : Linear) : GraphM Nat := do
  add ⟨.text .substr, [s, ← addLinear i, ← addLinear n]⟩

/-- The most pieces of a string of which to compare all beginnings and ends. -/
def maxCompared : Nat := 12

/-- Where two strings differ in how often they have a character (`differIn`). -/
def miscount (ps qs : List (Text ⊕ Nat)) : Option (Nat × Bool × Nat × Nat) :=
  let letters := (literalsOf ps ++ literalsOf qs).eraseDups
  let at_ (last : Bool) (m n : Nat) : Option (Nat × Bool × Nat × Nat) :=
    (letters.find? (differIn ps qs · last m n)).map (·, last, m, n)
  at_ true 0 0 <|>
    if ps.length ≤ maxCompared && qs.length ≤ maxCompared then
      [false, true].findSome? fun last => (List.range ps.length).findSome? fun m =>
        (List.range qs.length).findSome? fun n => at_ last m n
    else none

/-- Say what the operator of a node on strings means, and those below it. What needs more terms without
an end is only added when it is asked for. -/
partial def define (r : Nat) : GraphM Unit := do
  if (← get).defined.contains r || (← get).isOpen r || !(← get).concernsText r then return
  modify fun g => { g with defined := g.defined.insert r }
  if (← get).isText r then let _ ← lengthOf r
  let node := (← get).nodes[r]!
  for a in node.args do
    if (← get).isText a then define a
  -- An equation says it for all lengths at once.
  let g ← get
  let same ← match sameAs g.textTables r, node with
    | [a], _ => pure (some a)
    | [a, b], _ => some <$> add ⟨.text .append, [a, b]⟩
    | _, ⟨.text .ofInt, [a]⟩ => pure <| g.defined.fold (init := none) fun found w => match g.nodes[w]! with
      | ⟨.text .ofInt, [b]⟩ =>
        if w < r && g.linears[a]! == g.linears[b]! then some (min w (found.getD w)) else found
      | _ => found
    | _, _ => pure none
  if let some w := same then
    let e ← addEquation r w
    define w
    define e
    say (.meaning (.same r w e))
    unless node.op matches .text .ofInt do return
  match node with
  | ⟨.eq, [a, b]⟩ =>
    say (.meaning (.equal r))
    let t := (← get).textTables
    if let some (c, last, m, n) := miscount (pieces t maxPieces a) (pieces t maxPieces b) then
      say (.meaning (.count r c last m n))
  | ⟨.ite, _⟩ => say (.meaning (.branch r))
  | ⟨.text f, args⟩ => match f, args with
    | .length, [_] => say (.meaning (.length r))
    | .substr, [_, _, _] => say (.meaning (.part r))
    | .indexOf, [s, u, _] =>
      let m ← addPart s (← get).linears[r]! (← lengthOf u)
      let e ← addEquation m u
      define m
      define e
      say (.meaning (.found r m e))
    | .contains, [s, u] =>
      let k ← add ⟨.text .indexOf, [s, u, ← add ⟨.int 0, []⟩]⟩
      define k
      say (.meaning (.contains r k))
    | .replace, [s, u, v] =>
      let k ← add ⟨.text .indexOf, [s, u, ← add ⟨.int 0, []⟩]⟩
      define k
      let same ← addEquation r s
      let (x, y) := (← lengthOf s, ← lengthOf u)
      let k' := (← get).linears[k]!
      let next := k'.add y
      let before ← addPart s {} k'
      let after ← addPart s next (x.sub next)
      let w ← add ⟨.text .append, [before, ← add ⟨.text .append, [v, after]⟩]⟩
      let other ← add ⟨.eq, [r, w]⟩
      for t in [same, before, after, w, other] do define t
      say (.meaning (.replace r k same other before after))
    | .replaceAll, [s, u, _] =>
      let k ← add ⟨.text .indexOf, [s, u, ← add ⟨.int 0, []⟩]⟩
      let same ← addEquation r s
      define k
      define same
      say (.meaning (.replaceAll r k same))
    | .toCode, [s] =>
      let e ← add ⟨.eq, [← add ⟨.text .ofCode, [r]⟩, s]⟩
      let _ ← lengthOf (← get).nodes[e]!.args.head!
      say (.meaning (.code r e))
    | .ofCode, [_] =>
      say (.meaning (.character r (← add ⟨.text .toCode, [r]⟩)))
    | .toInt, [s] =>
      say (.meaning (.number r (← add ⟨.text (.member digits), [s]⟩)))
    | .ofInt, [_] =>
      let m ← add ⟨.text (.member numeral), [r]⟩
      let n ← add ⟨.text .toInt, [r]⟩
      define n
      say (.meaning (.numeral r m n))
    | _, _ => pure ()
  | _ => pure ()

/-- Say that the string of the index `r` has what is looked for at the position `j`, if it does. -/
def addOccurrence (r : Nat) (j : Linear) : GraphM Unit := do
  let ⟨.text .indexOf, [s, u, _]⟩ := (← get).nodes[r]! | return
  let m ← addPart s j (← lengthOf u)
  let e ← addEquation m u
  define m
  define e
  say (.meaning (.first r m e))

/-- Say where the sides of an equation between strings differ, if they do. -/
def addTextDifference (e : Nat) : GraphM Unit := do
  let ⟨.eq, [a, b]⟩ := (← get).nodes[e]! | return
  say (.meaning (.difference e (← add ⟨.text .difference, [a, b]⟩)))

/-- Say more about the operator of a node, in terms of shorter strings. `length` is that of the string
now. -/
def expand (r length : Nat) : GraphM Unit := do
  match (← get).nodes[r]! with
  | ⟨.text .toInt, [s]⟩ =>
    if length == 1 then
      let c ← add ⟨.text .toCode, [s]⟩
      define c
      say (.meaning (.digit r c))
    else
      modify fun g => { g with unfolded := g.unfolded.insert r }
      let last := (← lengthOf s).add { const := -1 }
      let h ← add ⟨.text .toInt, [← addPart s {} last]⟩
      let l ← add ⟨.text .toInt, [← addPart s last { const := 1 }]⟩
      define h
      define l
      say (.meaning (.decimal r h l))
  | ⟨.text .replaceAll, [s, u, v]⟩ =>
    modify fun g => { g with unfolded := g.unfolded.insert r }
    let k ← add ⟨.text .indexOf, [s, u, ← add ⟨.int 0, []⟩]⟩
    let (x, y) := (← lengthOf s, ← lengthOf u)
    let k' := (← get).linears[k]!
    let next := k'.add y
    let before ← addPart s {} k'
    let after ← addPart s next (x.sub next)
    let known := (← get).index.contains ⟨.text .replaceAll, [after, u, v]⟩
    let rest ← add ⟨.text .replaceAll, [after, u, v]⟩
    modify fun g => { g with after := if known then g.after.erase rest else g.after.insert rest (k, r) }
    let w ← add ⟨.text .append, [before, ← add ⟨.text .append, [v, rest]⟩]⟩
    let other ← add ⟨.eq, [r, w]⟩
    for t in [before, rest, w, other] do define t
    say (.meaning (.next r k other before rest))
  | _ => define r

/-- The code of the character of a string at a position. -/
def addCharacter (s k : Nat) : GraphM Unit := do
  define (← add ⟨.text .toCode, [← addPart s { const := k } { const := 1 }]⟩)

/-! ### The model that is given -/

/-- The constant that stands for a value of a declared sort. The reader accepts no symbol with
such a name. -/
def _root_.Eremos.Symbol.element (s n : Nat) : Symbol := ⟨s!"@value_{s}_{n}", [], .declared s⟩

/-- The constant that stands for the value of an array, since no operator has it as its result.
Another value can have the same name, so the model says whether this is the one. -/
def _root_.Eremos.Symbol.array (v : Val) : Symbol := ⟨s!"@array_{hash v}", [], v.srt⟩

/-- An index at which two arrays have different elements, or what is in only one of two sets. -/
def differsAt (x y : Val) : Option Val :=
  let (x, y) := (x.contents, y.contents)
  let indices := (x.entries ++ y.entries).map (·.1)
  match indices.find? fun i => x.read i != y.read i with
  | some i => some i
  | none =>
    if x.base == y.base then none
    else
      -- They differ everywhere else, so one of these values is such an index.
      let value (n : Nat) : Option Val := match x.srt with
        | .array .int _ => some (.int n)
        | .array .real _ => some (.real n)
        | .array (.word w) _ => if n == 0 || n.log2 < w then some (.word w n) else none
        | .array (.declared s) _ => some (.element s n)
        | _ => none
      (List.range (indices.length + 1)).findSome? fun n => (value n).filter (!indices.contains ·)

/-- A ground node that has a value, if there can be one. -/
partial def nodeOf (v : Val) : GraphM (Option Nat) := do
  match v with
  | .bool b => some <$> add ⟨.bool b, []⟩
  | .int n => some <$> add ⟨.int n, []⟩
  | .real q => some <$> add ⟨.real q, []⟩
  | .text s => some <$> add ⟨.text (.literal s), []⟩
  | .word w x => some <$> add ⟨.word w x.toNat, []⟩
  | .element s n =>
    let g ← get
    if let some t := g.elements[v]? then return some t
    let f := Symbol.element s n
    if g.model.any (·.tables.contains f) then some <$> add ⟨.const f.name f.result, []⟩
    else return none
  | .built d c fields =>
    let some ts := (← fields.mapM nodeOf).mapM id | return none
    some <$> add ⟨.construct d c, ts⟩
  | .array .. | .updated .. =>
    let g ← get
    if let some t := g.elements[v]? then return some t
    let f := Symbol.array v
    if (g.model.bind (·.tables[f]?)).any (·.default == v) then
      some <$> add ⟨.const f.name f.result, []⟩
    else return none
  | .set a =>
    if let some t := (← get).elements[v]? then return some t
    let some (.set s) := some v.srt | return none
    let mut found : Option Nat := none
    for (x, _) in a.entries do
      let some t ← nodeOf x | return none
      let one ← add ⟨.singleton, [t]⟩
      found ← match found with
        | none => pure (some one)
        | some u => some <$> add ⟨.setOp .union, [u, one]⟩
    match found with
    | some u => return some u
    | none => some <$> add ⟨.emptySet s, []⟩

/-- Read some arrays or sets at an index. This matters because of the node `because`. -/
def addEntry (because : Nat) (arrays : List Nat) (index : Val) : GraphM Unit := do
  let some j ← nodeOf index | return
  for a in arrays do
    let n ← addElement a j
    unless (← get).asked.contains (because, n) do
      want because n
      modify fun g => { g with asked := g.asked.insert (because, n) }

/-- Say which value a term has. For a declared sort, arrays and sets, that is said by an equation with
the first term with the value, and by one node that says that all of these are different. -/
def tellValue (a : Nat) : GraphM Unit := do
  let g ← get
  let some v := g.value a | return
  unless v matches .element .. | .built .. | .array .. | .updated .. | .set _ do return
  let some y ← nodeOf v | return
  if y != a then
    let _ ← add ⟨.eq, [a, y]⟩
  let mut todo := [y]
  while !todo.isEmpty do
    let y := todo.headD 0
    todo := todo.tail
    let g ← get
    if let .construct .. := g.nodes[y]!.op then todo := g.nodes[y]!.args ++ todo
    else if g.sorts[y]! matches some (.declared _) | some (.array ..) | some (.set _) then
      let s := g.sorts[y]!.getD .bool
      let all := g.told.getD s []
      if !all.contains y then
        let all := y :: all
        modify fun g => { g with told := g.told.insert s all }
        if all.length > 1 then
          let _ ← add ⟨.distinct, all⟩

/-- Add what the model says about the application `i` of a function to these arguments. -/
def addRows (i : Nat) (f : Symbol) (args : List Nat) : GraphM Unit := do
  let some t := (← get).model.bind (·.tables[f]?) | return
  -- The rows that can apply, with what is not known of the arguments. This does not use the graph
  -- later, which would keep its arrays shared while nodes are added.
  let possible (values : Array (Option Val)) : List (List (Nat × Val) × List Val × Val) :=
    t.rows.toList.filterMap fun (key, v) =>
      if key.length != args.length || v == t.default ||
        (args.zip key).any fun (a, u) => (values[a]!).any (· != u) then none
      else some (({ model := {}, values } : Known).open_ args key, key, v)
  let mut rows := []
  for (unknown, key, v) in possible (← get).values do
    let mut tests := []
    for (a, u) in unknown do
      let some y ← nodeOf u | return
      let isNew := !(← get).index.contains ⟨.eq, [a, y]⟩
      tests := (← add ⟨.eq, [a, y]⟩) :: tests
      if isNew then addComparisons a y
    let test :: more := tests | return
    let r ← more.foldlM (fun r t => add ⟨.and, [t, r]⟩) test
    let some y ← nodeOf v | return
    tellValue y
    let e ← add ⟨.eq, [i, y]⟩
    modify fun g => { g with pending := g.pending.push (.row e r key) }
    rows := (r, key) :: rows
  let some y ← nodeOf t.default | return
  tellValue y
  let e ← add ⟨.eq, [i, y]⟩
  modify fun g => { g with
    pending := g.pending.push (.default e rows), tests := g.tests.insert i (rows.map (·.1)) }

/-- Add what the model says about the node `i`, which reads the array or set `a` at the index `j`. -/
def addEntries (i a j : Nat) : GraphM Unit := do
  let g ← get
  let some u := (g.value a).map (·.contents) | return
  let some base := u.base | return
  if (g.value j).isSome then return
  let mut rows := []
  for (index, v) in u.entries do
    let some x ← nodeOf index | return
    let isNew := !(← get).index.contains ⟨.eq, [j, x]⟩
    let r ← add ⟨.eq, [j, x]⟩
    if isNew then addComparisons j x
    let some y ← nodeOf v | return
    tellValue y
    let e ← add ⟨.eq, [i, y]⟩
    modify fun g => { g with pending := g.pending.push (.entry e r index) }
    rows := (r, index) :: rows
  let some y ← nodeOf base | return
  tellValue y
  let e ← add ⟨.eq, [i, y]⟩
  modify fun g => { g with
    pending := g.pending.push (.elsewhere e rows), tests := g.tests.insert i (rows.map (·.1)) }

/-- Say that a term of a declared sort has one of its values, if these are finitely many. -/
def addChoices (i : Nat) : GraphM Unit := do
  let g ← get
  let some (.declared s) := g.sorts[i]! | return
  let some n := g.model.bind (·.sizes[s]?) | return
  let mut equations := []
  for j in [0:n] do
    let some y ← nodeOf (.element s j) | return
    tellValue y
    equations := (← add ⟨.eq, [i, y]⟩) :: equations
  let found := equations.reverse
  modify fun g => { g with
    pending := g.pending.push (.finite i found), choices := g.choices.insert i found }

/-- Add the terms that say what a field of a bit-vector is. -/
def addField (i : Nat) (f : Field) : GraphM Unit := do
  let x ← add ⟨.wordToInt, [f.arg]⟩
  let q ← add ⟨.div (2 ^ f.low : Nat), [x]⟩
  let r ← match f.width with
    | some n => addMod (2 ^ n : Nat) q
    | none => pure q
  let t ← add ⟨.mul, [← add ⟨.int (2 ^ f.back : Nat), []⟩, r]⟩
  let _ ← add ⟨.eq, [← add ⟨.wordToInt, [i]⟩, t]⟩

/-- Add the terms that the axioms need for the nodes from `start` on. -/
def addTerms (start : Nat) : GraphM Unit := do
  let g ← get
  let stop := g.nodes.size
  -- Whether a node is used by something that is not a sum.
  let used := g.nodes.foldl (start := start) (init := Array.replicate stop false) fun used n =>
    if isSum n.op then used else n.args.foldl (·.set! · true) used
  for i in [start:stop] do
    -- Do not keep the graph in a variable while nodes are added, since all of its arrays would be
    -- copied.
    if (← get).isOpen i || ((← get).value i).isSome then continue
    let n := (← get).nodes[i]!
    if (← get).model.isSome then
      for a in n.args do tellValue a
      addChoices i
    unless (← get).synthetic.contains i do
      if let some f := fieldOf (← get).sums n then addField i f
    match n with
    | ⟨.eq, [a, b]⟩ =>
      addComparisons a b
      define i
    | ⟨.text _, _⟩ | ⟨.ite, _⟩ => define i
    | ⟨.apply f ps s, args⟩ => addRows i ⟨f, ps, s⟩ args
    | ⟨.read, [a, j]⟩ | ⟨.member, [a, j]⟩ => addEntries i a j
    | ⟨.wordBinary .and w, [a, b]⟩ | ⟨.wordBinary .or w, [a, b]⟩ | ⟨.wordBinary .xor w, [a, b]⟩ =>
      if let some n := (← get).index[(⟨.wordBinary .and w, [a, b]⟩ : Node)]? then
        for op in [WordBinary.or, .xor] do
          if let some r := (← get).index[(⟨.wordBinary op w, [a, b]⟩ : Node)]? then
            let rest ← if op == .or then pure n else add ⟨.wordBinary .add w, [n, n]⟩
            let sum ← add ⟨.wordBinary .add w, [a, b]⟩
            let _ ← add ⟨.eq, [← add ⟨.wordBinary .add w, [r, rest]⟩, sum]⟩
    | ⟨.mod k, [a]⟩ => let _ ← addMod k a
    | ⟨.quotient, [a, b]⟩ | ⟨.remainder, [a, b]⟩ => addDivision a b
    | ⟨.mul, _⟩ => relateProduct i
    | ⟨.realMul, _⟩ => relatePower i
    | ⟨.realDiv, [a, b]⟩ =>
      let m ← add ⟨.realMul, [b, i]⟩
      relatePower m
      let _ ← add ⟨.eq, [a, m]⟩
    | ⟨op, _⟩ =>
      if let some (.word w) := (← get).sorts[i]! then
        let x := (← get).sums[i]!
        if isSum op && used[i]! && x != .term i && x != (← get).linears[i]! then
          let m ← addMod (2 ^ w : Nat) (← addLinear x)
          let _ ← add ⟨.eq, [← add ⟨.wordToInt, [i]⟩, m]⟩
  completePowers

/-! ## Bits at a position -/

/-- The most nodes that stand for bits. -/
def maxBits : Nat := 3000

/-- A bit-vector of width `w` with this value. `build` adds it if there is none. -/
def ofSum (w : Nat) (x : Linear) (build : GraphM Nat) : GraphM Nat := do
  let x := x.wrap w
  let g ← get
  let plain : Option Nat := match x with
    | ⟨0, [(t, 1)]⟩ => if g.sorts[t]! == some (.word w) then some t else none
    | _ => none
  if x.terms.isEmpty then add ⟨.word w (x.const % (2 ^ w : Nat)).toNat, []⟩
  else if let some t := plain then return t
  else if let some t := g.sumsOf[x]? then return t
  else
    let t ← build
    modify fun g => { g with sumsOf := g.sumsOf.insert x t }
    return t

/-- The sum of two positions, or their difference. -/
def shift (w : Nat) (j o : Nat) (up : Bool) : GraphM Nat := do
  let g ← get
  let (x, y) := (g.sums[j]!, g.sums[o]!)
  ofSum w (if up then x.add y else x.sub y) do
    add ⟨.wordBinary .add w, [j, ← if up then pure o else add ⟨.wordUnary .neg w, [o]⟩]⟩

/-- The exponent, if a node is a power of two. -/
def powerOf (g : Graph) (w m : Nat) : Option Nat :=
  let x := g.linears[m]!
  if x.terms.isEmpty then (exponent? x.const).filter (· < w) else none

mutual

/-- Add the node for the bit of `u` at the position `j`, with those that it depends on. -/
partial def bitOf (w u j : Nat) : GraphM Nat := do
  let node : Node := ⟨.wordBinary .lshr w, [u, j]⟩
  let isNew := !(← get).index.contains node
  let n ← add node
  if isNew then modify fun g => { g with synthetic := g.synthetic.insert n }
  if (← get).bits.contains n || (← get).bits.size ≥ maxBits then return n
  modify fun g => { g with
    bits := g.bits.insert n { term := u, position := j }
    positions := g.positions.insert u ((j, n) :: g.positions.getD u []) }
  let say (axiomParts : List Nat) (b : Bit) : GraphM Unit := modify fun g => { g with
    bits := g.bits.insert n { b with term := u, position := j }
    pending := g.pending.push (.position (.bit n axiomParts)) }
  let less (a b : Nat) : GraphM Nat := add ⟨.wordLt, [a, b]⟩
  -- As in `addTerms`, do not keep the graph in a variable.
  let sum := (← get).sums[u]!
  if let some c := (← get).index[(⟨.wordUnary .lowest w, [u]⟩ : Node)]? then
    let lt ← less j c
    modify fun g => { g with pending := g.pending.push (.position (.below n c lt)) }
  if let some c := (← get).index[(⟨.wordUnary .highest w, [u]⟩ : Node)]? then
    let lt ← less c j
    modify fun g => { g with pending := g.pending.push (.position (.above n c lt)) }
  let both (a b : Nat) : GraphM Unit := do
    let parts := [← bitOf w a j, ← bitOf w b j]
    say parts { term := u, position := j, parts }
  -- The bits of `-1 - a`.
  let inverted (a : Nat) : GraphM Unit := do
    let x ← bitOf w a j
    say [x] { term := u, position := j, parts := [x] }
  -- The bits of `a * 2 ^ k`.
  let scaled (a k : Nat) : GraphM Unit := do
    let o ← add ⟨.word w k, []⟩
    let x ← bitOf w a (← shift w j o false)
    let lt ← less j o
    say [x, lt, o]
      { term := u, position := j, tests := [lt], parts := [x], guard := some (lt, false) }
  -- The bits of `a - 1` or `-a`.
  let below (a : Nat) : GraphM Unit := do
    let c ← lowestOf w a
    let x ← bitOf w a j
    let lt ← less j c
    let gt ← less c j
    let also := [← bitOf w a c]
    say [x, c, lt, gt]
      { term := u, position := j, tests := [lt, gt], parts := [x], guard := some (gt, true), also }
  -- The bits of `a + b`, if no bit is one in both, and those of `a - c`, if `a` has those of `c`.
  let sumOf (a b : Nat) : GraphM Unit := do
    let and (x y : Nat) : GraphM Nat := add ⟨.wordBinary .and w, [x, y]⟩
    let not (x : Nat) : GraphM Nat := add ⟨.wordUnary .not w, [x]⟩
    let (overlap, value) ← match (← get).nodes[b]! with
      | ⟨.wordUnary .neg _, [c]⟩ => pure (← and c (← not a), ← and a (← not c))
      | _ => pure (← and a b, ← add ⟨.wordBinary .or w, [a, b]⟩)
    let test ← add ⟨.eq, [overlap, ← add ⟨.word w 0, []⟩]⟩
    let e ← add ⟨.eq, [u, value]⟩
    let m ← bitOf w value j
    modify fun g => { g with
      overlaps := g.overlaps.insert test u
      -- The sum can be an old node, which has a new axiom now.
      pending := (g.pending.push (.position (.agree n m e))).push (.node u)
      bits := g.bits.insert n
        { term := u, position := j, tests := [test], parts := [m], guard := some (test, true) } }
  if (← get).linears[u]!.terms.isEmpty then say [] { term := u, position := j }
  else match (← get).nodes[u]! with
    | ⟨.wordBinary .and _, [a, b]⟩ | ⟨.wordBinary .or _, [a, b]⟩
    | ⟨.wordBinary .xor _, [a, b]⟩ => both a b
    | ⟨.ite, [c, a, b]⟩ =>
      let parts := [← bitOf w a j, ← bitOf w b j]
      say parts { term := u, position := j, tests := [c], parts }
    | ⟨.wordBinary .lshr _, [a, o]⟩ =>
      let d ← shift w j o true
      let x ← bitOf w a d
      let lt ← less d j
      say [x, lt]
        { term := u, position := j, tests := [lt], parts := [x], guard := some (lt, false) }
    | ⟨.wordBinary .urem _, [a, m]⟩ =>
      if let some k := (← get).powerOf w m then
        let o ← add ⟨.word w k, []⟩
        let x ← bitOf w a j
        let lt ← less j o
        say [x, lt, o]
          { term := u, position := j, tests := [lt], parts := [x], guard := some (lt, true) }
    | ⟨.wordBinary .udiv _, [a, m]⟩ =>
      if let some k := (← get).powerOf w m then
        let o ← add ⟨.word w k, []⟩
        let d ← shift w j o true
        let x ← bitOf w a d
        let lt ← less d j
        say [x, lt, o]
          { term := u, position := j, tests := [lt], parts := [x], guard := some (lt, false) }
    | ⟨.wordUnary .not _, [a]⟩ => inverted a
    | ⟨.wordUnary .neg _, [a]⟩ => below a
    | ⟨.wordBinary .shl _, [a, o]⟩ =>
      let amount := (← get).linears[o]!
      if amount.terms.isEmpty then
        if amount.const < w then scaled a amount.const.toNat
      else
        let x ← bitOf w a (← shift w j o false)
        let lt ← less j o
        say [x, lt]
          { term := u, position := j, tests := [lt], parts := [x], guard := some (lt, false) }
    | ⟨op, args⟩ =>
      -- What the sum says that it is, or a sum or product with a constant.
      let withConstant (a b : Nat) : GraphM Unit := do
        let y := (← get).sums[b]!
        if op matches .wordBinary .add _ then
          if (y.sub { const := -1 }).wrap w == {} then below a
        else if op matches .wordBinary .mul _ then
          if let some k := exponent? (y.const % (2 ^ w : Nat)) then scaled a k
      match sum with
      | ⟨c, [(t, k)]⟩ =>
        if t == u || (← get).sorts[t]! != some (.word w) then pure ()
        else if c == -1 && k == -1 then inverted t
        else if (c == -1 && k == 1) || (c == 0 && k == -1) then below t
        else if c == 0 then
          if let some e := exponent? (k % (2 ^ w : Nat)) then scaled t e
      | _ =>
        if let [a, b] := args then
          if (← get).sums[b]!.terms.isEmpty then withConstant a b
          else if (← get).sums[a]!.terms.isEmpty then withConstant b a
      if op matches .wordBinary .add _ then
        if ((← get).bits[n]?).all (·.parts.isEmpty) then
          if let [a, b] := args then sumOf a b
  return n

/-- Add the position of the lowest bit of `a`, and the bit there. -/
partial def lowestOf (w a : Nat) : GraphM Nat := do
  let node : Node := ⟨.wordUnary .lowest w, [a]⟩
  if let some c := (← get).index[node]? then return c
  let c ← add node
  for (j, n) in (← get).positions.getD a [] do
    let lt ← add ⟨.wordLt, [j, c]⟩
    modify fun g => { g with pending := g.pending.push (.position (.below n c lt)) }
  let _ ← bitOf w a c
  return c

end

/-- The same for the highest bit. -/
def highestOf (w a : Nat) : GraphM Nat := do
  let node : Node := ⟨.wordUnary .highest w, [a]⟩
  if let some c := (← get).index[node]? then return c
  let c ← add node
  for (j, n) in (← get).positions.getD a [] do
    let lt ← add ⟨.wordLt, [c, j]⟩
    modify fun g => { g with pending := g.pending.push (.position (.above n c lt)) }
  let _ ← bitOf w a c
  return c

/-- Say that two nodes stand for the same bit if an equation `e` holds, of the terms or of the
positions. -/
def agree (n m e : Nat) : GraphM Unit :=
  modify fun g => { g with
    pending := g.pending.push (.position (.agree n m e))
    same := (g.same.insert n ((e, m) :: g.same.getD n [])).insert m ((e, n) :: g.same.getD m []) }

/-- Ask for a bit because of the node `i`. -/
def root (i n : Nat) : GraphM Unit := modify fun g => { g with roots := g.roots.push (i, n) }

/-- The axioms about the nodes from `start` on, and those that are new. `p` has the nodes of the graph. -/
def axioms (g : Graph) (p : Problem) (start : Nat) : Array (Cover × Axiom) :=
  let t : Tables := {
    sorts := g.sorts, linears := g.linears, quotients := g.quotients, sums := g.sums
    polynomials := g.polynomials, fractions := .mk fun _ => #[], free := g.free, lengths := #[] }
  let known := g.model.map fun model => { model, values := g.values }
  g.clauses.extract g.stated g.clauses.size ++
  g.pending.flatMap (fun a => ((a.covers p t g.index known).map ((·, a))).toArray) ++
  (Array.range' start (g.nodes.size - start)).flatMap fun i =>
    if g.isOpen i then #[]
    else if (g.value i).isSome then
      (((Axiom.value i).covers p t g.index known).map ((·, .value i))).toArray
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
      modify fun g =>
        if g.strategy.isNone || !(g.nodes[a]!.op matches .forall ..) then g
        else
          let (first, outer) := g.originals.getD a (a, [])
          { g with originals := g.originals.insertIfNew b (first, env ++ outer) }
  return { quantifier := q, terms, result, pairs := s.pairs.toList }

/-- A term of a sort, for when it does not matter which. -/
def anyOf (s : Srt) : GraphM Nat := do
  match s with
  | .bool => add ⟨.bool true, []⟩
  | .int => add ⟨.int 0, []⟩
  | .real => add ⟨.real 0, []⟩
  | .string => add ⟨.text (.literal []), []⟩
  | .word w => add ⟨.word w 0, []⟩
  | .set s => add ⟨.emptySet s, []⟩
  | .declared _ | .datatype _ | .array _ _ => add ⟨.witness 0 s, [← add ⟨.bool true, []⟩]⟩

/-- Instances that show that a quantifier is false, for all of its variables. -/
partial def refute (q : Nat) : GraphM (List Instance) := do
  match (← get).nodes[q]! with
  | ⟨.forall l s, [body]⟩ =>
    let g ← get
    let node : Node := if g.loose then ⟨.const s!"@{g.nodes.size}" s, []⟩ else ⟨.witness l s, [body]⟩
    let i ← instantiate q [← add node]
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
    else if n.op matches .apply .. | .construct .. | .select .. | .read | .write | .singleton |
        .setOp _ | .member then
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

/-- Add the atoms of a term of a pattern to those that there are. `slot` has the slots of nodes, and
`base` is the level of the first variable. -/
partial def atoms (g : Graph) (base a : Nat) :
    Nat × Std.HashMap Nat Nat × Array Atom → Nat × Std.HashMap Nat Nat × Array Atom :=
  fun (slots, slot, atoms) => Id.run do
    if !g.isOpen a || slot.contains a then return (slots, slot, atoms)
    let n := g.nodes[a]!
    if let .var l _ := n.op then return (slots, slot.insert a (l - base), atoms)
    let (slots, slot, atoms) := n.args.foldl (fun s b => g.atoms base b s) (slots, slot, atoms)
    let places := n.args.map fun b => (slot[b]?).elim (.ground b) .slot
    return (slots + 1, slot.insert a slots,
      atoms.push { head := g.head[a]!, places := (Place.slot slots :: places).toArray })

/-- Add the terms with variables in `a` to those that there are. `known` has what nodes became. -/
partial def addParts (g : Graph) (base a : Nat) :
    Std.HashMap Nat Arg × Array Part → Std.HashMap Nat Arg × Array Part :=
  fun (known, parts) => Id.run do
    if known.contains a then return (known, parts)
    if !g.isOpen a then return (known.insert a (.ground a), parts)
    let n := g.nodes[a]!
    if let .var l _ := n.op then return (known.insert a (.var (l - base)), parts)
    -- Nothing is known of a quantifier inside.
    let args := if n.op matches .forall .. | .witness .. then [] else n.args
    let (known, parts) := args.foldl (fun s b => g.addParts base b s) (known, parts)
    let args := args.map fun b => known.getD b default
    return (known.insert a (.part parts.size), parts.push { op := n.op, head := g.head[a]!, args })

/-- Work out how to look for instances of a quantifier with a pattern. If that is empty, any terms
of the right sorts will do. -/
def plan (g : Graph) (q : Nat) (pattern : List Nat) : Plan :=
  let (vars, _) := g.variables q
  let has (x : Nat × Srt) : Bool := pattern.any fun t => g.free[t]!.contains x
  let count := if pattern.isEmpty then vars.length
    else vars.length - (vars.reverse.takeWhile (!has ·)).length
  let vars := vars.take count
  let base := match g.nodes[q]!.op with
    | .forall l _ => l
    | _ => 0
  let (slots, _, atoms) := pattern.foldl (fun s t => g.atoms base t s) (count, {}, #[])
  let body := (List.range count).foldl (init := q) fun q _ => g.nodes[q]!.args.headD 0
  { pattern, vars, atoms, slots, complete := vars.all has, body, base }

/-- What the instances of a plan say: the terms with variables, each after its arguments, and which
of them it is. This can be large, so it is only worked out for a quantifier with a match. -/
def parts (g : Graph) (plan : Plan) : Array Part × Arg :=
  let (known, parts) := g.addParts plan.base plan.body ({}, #[])
  (parts, known.getD plan.body default)

end Graph

end Eremos.Cover
