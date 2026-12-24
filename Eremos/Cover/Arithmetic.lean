import Eremos.Cover.Check
import Eremos.Cover.Graph
import Eremos.Cover.Simplex

/-!
# Linear arithmetic in a cell

Finds out whether the inequalities that a cell implies have a rational solution, and
if not, which weighted sum of them is a contradiction.

The variables of the simplex are the terms that are not sums, and the sums that are
compared with something. Divided by the common divisor of its coefficients, a sum has
integer values, so that its bounds can be rounded.

Nothing here is proven: the checker adds up the inequalities again.
-/

namespace Eremos.Cover

/-- A bound on a variable of the simplex, which holds when a Boolean has some value. -/
structure Bound where
  source : Source
  condition : Option (Nat × Bool)
  var : Nat
  lower : Bool
  value : Int
  /-- What the source says is not negative. -/
  expression : Linear
deriving Inhabited

/-- A product of two terms that are not constant. -/
structure Product where
  node : Nat
  a : Nat
  b : Nat
  /-- The arguments as expressions. -/
  first : Linear
  second : Linear
deriving Inhabited

/-- An inequality that is added during the search. It holds in the cells that imply the
facts. -/
structure Cut where
  source : Source
  facts : List (Nat × Dom)
  var : Nat
  lower : Bool
  value : Int
  /-- How many other sources the source is made of. -/
  size : Nat := 1
deriving Inhabited

/-- A term that equals `scale * var + const`, so that its domain bounds the variable. -/
structure Bounded where
  node : Nat
  var : Nat
  scale : Int
  const : Int
deriving Inhabited

/-- What bounds a variable: the element `k` of `Arithmetic.bounds`, of `Arithmetic.bounded` or of
`Bounds.cuts`. These three grow, so the kind is part of the number. -/
abbrev Cause := Nat

namespace Cause

inductive Kind where
  | bound | bounded | cut

@[inline] def of (kind : Kind) (k : Nat) : Cause := match kind with
  | .bound => 3 * k
  | .bounded => 3 * k + 1
  | .cut => 3 * k + 2

@[inline] def kind (c : Cause) : Kind := match c % 3 with
  | 0 => .bound
  | 1 => .bounded
  | _ => .cut

@[inline] def index (c : Cause) : Nat := c / 3

end Cause

structure Arithmetic where
  bounds : Array Bound := #[]
  bounded : Array Bounded := #[]
  products : Array Product := #[]
  /-- The products of two single terms, by these in either order. -/
  pairs : Std.HashMap (Nat × Nat) Nat := {}
  /-- The terms in these products. -/
  factors : Array Nat := #[]
  /-- The indices of bounds about nothing but factors. -/
  aboutFactors : Array Nat := #[]
  /-- The nodes that are sums of several terms, and those of them about nothing but factors. -/
  sums : Array Nat := #[]
  sumsOfFactors : Array Nat := #[]
  /-- The equations and the comparisons between integers. -/
  equations : Array Nat := #[]
  comparisons : Array Nat := #[]
  /-- How many of the sums in `Graph.splits` have a row in the simplex. -/
  splits : Nat := 0
  /-- The bounds that depend on the domain of each term. -/
  users : Array (Array Cause) := #[]
  /-- The term that each variable stands for, if any. -/
  termOf : Array (Option Nat) := #[]
  varOf : Std.HashMap Nat Nat := {}
  rows : Std.HashMap (List (Nat × Int)) Nat := {}
  simplex : Simplex := {}
deriving Inhabited

namespace Arithmetic

/-- The variable for a term. -/
def term (a : Arithmetic) (t : Nat) : Nat × Arithmetic :=
  match a.varOf[t]? with
  | some v => (v, a)
  | none =>
    let (v, simplex) := a.simplex.addVar
    (v, { a with simplex, termOf := a.termOf.push (some t), varOf := a.varOf.insert t v })

/-- An expression that is not constant, as `scale * var + const`. -/
def row (a : Arithmetic) (x : Linear) : Nat × Int × Arithmetic := Id.run do
  let mut a := a
  let mut terms := []
  for (t, c) in x.terms do
    let (v, a') := a.term t
    a := a'
    terms := (v, c) :: terms
  let g : Int := x.divisor
  terms := terms.mergeSort fun s t => s.1 ≤ t.1
  let scale := if (terms.head?.map (·.2)).getD 1 < 0 then -g else g
  terms := terms.map fun (v, c) => (v, c / scale)
  if let [(v, 1)] := terms then return (v, scale, a)
  if let some v := a.rows[terms]? then return (v, scale, a)
  let (v, simplex) := a.simplex.addRow terms
  return (v, scale, { a with simplex, rows := a.rows.insert terms v, termOf := a.termOf.push none })

/-- `x ≥ 0`, where `x = scale * var + const`, as a bound on the variable: whether it is a
lower one, and its value. -/
def boundOf (scale const : Int) : Bool × Int :=
  let bound := const / scale.natAbs
  if 0 < scale then (true, -bound) else (false, bound)

/-- Add the bound that a source gives when a Boolean has some value. -/
def addBound (a : Arithmetic) (p : Problem) (sorts : Array (Option Srt)) (linears : Array Linear) (source : Source)
    (condition : Option (Nat × Bool)) : Arithmetic :=
  let get (t : Nat) : Dom := match condition with
    | some (c, b) => if c == t then .bool b else .any
    | none => .any
  match inequality p sorts linears get source with
  | none => a
  | some x =>
    if x.terms.isEmpty then a
    else
      -- scale * var + const ≥ 0
      let (var, scale, a) := a.row x
      let (lower, value) := boundOf scale x.const
      { a with bounds := a.bounds.push { source, condition, var, lower, value, expression := x } }

/-- Let the domain of the node `t`, which is a sum, bound that sum. -/
def bindSum (a : Arithmetic) (linears : Array Linear) (t : Nat) : Arithmetic :=
  let (var, scale, a) := a.row linears[t]!
  { a with bounded := a.bounded.push { node := t, var, scale, const := linears[t]!.const } }

/-- Add everything that the nodes from `start` on say about linear arithmetic. `p` has the nodes
of the graph, and `shared` are numbers that can turn out to be equal because of functions. Also
returns the bounds that are new. The simplex can have variables that were added for cuts. -/
def extend (a : Arithmetic) (g : Graph) (p : Problem) (start : Nat) (shared : Array Nat) :
    Arithmetic × Array Cause := Id.run do
  let sorts := g.sorts
  let linears := g.linears
  let isNumber (t : Nat) : Bool := sorts.getD t none matches some .int | some (.word _)
  let (bounds, bounded, products) := (a.bounds.size, a.bounded.size, a.products.size)
  let variables := a.simplex.rowOf.size
  let mut a := { a with
    termOf := a.termOf ++ Array.replicate (variables - a.termOf.size) none
    users := a.users ++ Array.replicate (p.nodes.size - a.users.size) #[] }
  let nodes := g.groundFrom start
  for i in nodes do
    let source (upper : Bool) : Source := .relation i upper
    match p.nodes[i]! with
    | ⟨.le, _⟩ | ⟨.wordLt, _⟩ =>
      if p.nodes[i]!.op matches .le then a := { a with comparisons := a.comparisons.push i }
      a := a.addBound p sorts linears (source true) (some (i, true))
      a := a.addBound p sorts linears (source true) (some (i, false))
    | ⟨.eq, [b, _]⟩ =>
      if sorts[b]! == some .int then a := { a with equations := a.equations.push i }
      if isNumber b then
        for upper in [true, false] do a := a.addBound p sorts linears (source upper) (some (i, true))
    | ⟨.ite, [c, _, _]⟩ =>
      if isNumber i then
        for value in [true, false] do
          for upper in [true, false] do a := a.addBound p sorts linears (source upper) (some (c, value))
    | ⟨.div _, _⟩ | ⟨.wordBinary .and _, _⟩ | ⟨.wordBinary .or _, _⟩
    | ⟨.wordBinary .urem _, _⟩ | ⟨.wordBinary .lshr _, _⟩ =>
      for upper in [true, false] do a := a.addBound p sorts linears (source upper) none
    | _ => pure ()
  -- Domains bound the terms in these inequalities, and the arguments of products.
  for i in nodes do
    if let ⟨.mul, [b, c]⟩ := p.nodes[i]! then
      if linears[i]! == .term i then
        let (first, second) := (linears[b]!, linears[c]!)
        a := { a with products := a.products.push { node := i, a := b, b := c, first, second } }
        for x in [.term i, first, second] do
          for (t, _) in x.terms do a := (a.term t).2
        for t in [b, c] do
          unless linears[t]!.terms.isEmpty || linears[t]! == .term t do a := a.bindSum linears t
    let several := !(linears[i]!.terms matches [] | [_])
    if several && isNumber i then a := { a with sums := a.sums.push i }
  for i in g.splits.extract a.splits do a := a.bindSum linears i
  a := { a with splits := g.splits.size }
  let factors := a.factors.size
  for k in [products:a.products.size] do
    let q := a.products[k]!
    if let ([(b, 1)], [(c, 1)]) := (q.first.terms, q.second.terms) then
      if q.first.const == 0 && q.second.const == 0 && !a.pairs.contains (b, c) then
        a := { a with
          pairs := (a.pairs.insert (b, c) q.node).insert (c, b) q.node
          factors := a.factors ++ (([b, c].filter (!a.factors.contains ·)).eraseDups).toArray }
  unless a.factors.isEmpty do
    let about (k : Nat) : Bool :=
      a.bounds[k]!.expression.terms.all fun (t, _) => a.factors.contains t
    let aboutFactors :=
      if a.factors.size == factors then
        a.aboutFactors ++ (Array.range' bounds (a.bounds.size - bounds)).filter about
      else (Array.range a.bounds.size).filter about
    let sumsOfFactors := a.sums.filter fun i =>
      linears[i]!.terms.all fun (t, _) => a.factors.contains t
    a := { a with aboutFactors, sumsOfFactors }
  for t in shared do
    for (u, _) in linears[t]!.terms do a := (a.term u).2
  for v in [variables:a.termOf.size] do
    if let some t := a.termOf[v]! then
      a := { a with bounded := a.bounded.push { node := t, var := v, scale := 1, const := 0 } }
  let mut new := #[]
  let mut users := a.users
  a := { a with users := #[] }
  for k in [bounds:a.bounds.size] do
    new := new.push (Cause.of .bound k)
    if let some (c, _) := a.bounds[k]!.condition then
      users := users.modify c (·.push (Cause.of .bound k))
  for k in [bounded:a.bounded.size] do
    new := new.push (Cause.of .bounded k)
    users := users.modify a.bounded[k]!.node (·.push (Cause.of .bounded k))
  return ({ a with users }, new)

end Arithmetic

/-- Facts that contradict each other, and why. -/
structure Refutation where
  facts : List (Nat × Dom)
  reason : Reason

/-- A bound that was replaced. -/
structure Replaced where
  /-- The length of the search's trail at the time. -/
  time : Nat
  var : Nat
  lower : Bool
  old : Option Int
  why : Nat
deriving Inhabited

/-- The bounds that hold in the current cell. -/
structure Bounds where
  simplex : Simplex := {}
  /-- The variable for each expression, as in `Arithmetic.rows`. -/
  rows : Std.HashMap (List (Nat × Int)) Nat := {}
  cuts : Array Cut := #[]
  /-- The cuts with a fact about each term. -/
  cutsOf : Std.HashMap Nat (Array Cause) := {}
  /-- Where each bound comes from. -/
  whyLo : Array Cause := #[]
  whyHi : Array Cause := #[]
  replaced : Array Replaced := #[]
  /-- How much of the search's trail has been looked at. -/
  seen : Nat := 0
  /-- A variable whose bounds contradict each other. -/
  clash : Option Nat := none
deriving Inhabited

namespace Bounds

/-- Add everything that new nodes say about linear arithmetic (`Arithmetic.extend`). Only one of
the two has the simplex and the rows at a time, so that they are updated in place. -/
def extend (s : Bounds) (a : Arithmetic) (g : Graph) (p : Problem) (start : Nat)
    (shared : Array Nat) : Arithmetic × Bounds × Array Cause :=
  let a := { a with simplex := s.simplex, rows := s.rows }
  let s := { s with simplex := {}, rows := {} }
  let (a, new) := a.extend g p start shared
  let (simplex, rows) := (a.simplex, a.rows)
  let grow (why : Array Cause) : Array Cause :=
    why ++ Array.replicate (simplex.rowOf.size - why.size) 0
  ({ a with simplex := {}, rows := {} },
    { s with simplex, rows, whyLo := grow s.whyLo, whyHi := grow s.whyHi }, new)

/-- Go back to when the search's trail had the length `time`. -/
def backtrack (s : Bounds) (time : Nat) : Bounds := Id.run do
  let mut s := { s with seen := min s.seen time, clash := none }
  while (s.replaced.back?.any (time < ·.time)) do
    let r := s.replaced.back!
    s := { s with replaced := s.replaced.pop }
    if r.lower then
      s := { s with
        simplex := { s.simplex with lo := s.simplex.lo.set! r.var r.old }
        whyLo := s.whyLo.set! r.var r.why }
    else
      s := { s with
        simplex := { s.simplex with hi := s.simplex.hi.set! r.var r.old }
        whyHi := s.whyHi.set! r.var r.why }
  return s

def tighten (s : Bounds) (v : Nat) (lower : Bool) (b : Int) (why time : Nat) : Bounds :=
  let old := if lower then s.simplex.lo[v]! else s.simplex.hi[v]!
  if old.any fun o => if lower then b ≤ o else o ≤ b then s
  else
    let other := if lower then s.simplex.hi[v]! else s.simplex.lo[v]!
    let clash := if other.any fun o => if lower then o < b else b < o then some v else s.clash
    let oldWhy := if lower then s.whyLo[v]! else s.whyHi[v]!
    let s := { s with
      replaced := s.replaced.push { time, var := v, lower, old, why := oldWhy }, clash }
    let s := if lower then { s with whyLo := s.whyLo.set! v why }
      else { s with whyHi := s.whyHi.set! v why }
    { s with simplex := s.simplex.setBound v lower b }

/-- Look at one bound, or at the bounds that a domain gives, or at a cut. -/
def visit (s : Bounds) (a : Arithmetic) (doms : Array Dom) (k : Cause) (time : Nat) : Bounds :=
  match k.kind with
  | .bound =>
    let b := a.bounds[k.index]!
    let holds := match b.condition with
      | some (c, value) =>
        let I := (doms.getD c .any).itv
        if value then I.isTrue else I.isFalse
      | none => true
    if holds then s.tighten b.var b.lower b.value k time else s
  | .cut =>
    let c := s.cuts[k.index]!
    let holds := c.facts.all fun (t, fact) =>
      let d := doms.getD t .any
      d.meet fact == d
    if holds then s.tighten c.var c.lower c.value k time else s
  | .bounded =>
    let b := a.bounded[k.index]!
    let I := (doms.getD b.node .any).itv
    -- scale * var + const is at least I.lo and at most I.hi.
    let g : Int := b.scale.natAbs
    let positive := 0 < b.scale
    let s := match I.lo with
      | some l =>
        let l := -((b.const - l) / g)
        s.tighten b.var positive (if positive then l else -l) k time
      | none => s
    match I.hi with
    | some h =>
      let h := (h - b.const) / g
      s.tighten b.var (!positive) (if positive then h else -h) k time
    | none => s

/-- Whether the inequalities have a solution, with at most `fuel` pivots. -/
def check (s : Bounds) (a : Arithmetic) (doms : Array Dom) (fuel : Nat) :
    Option Refutation × Bounds := Id.run do
  let (outcome, simplex) := if s.clash.isSome then (.limit, s.simplex) else s.simplex.solve fuel
  let s := { s with simplex }
  let (lo, hi) := (simplex.lo, simplex.hi)
  -- Weights for bounds: the variable, whether it is its lower bound, and the bound.
  let mut found : List (Nat × Nat × Bool × Int) := []
  if let some v := s.clash then
    found := [(1, v, true, lo[v]!.getD 0), (1, v, false, hi[v]!.getD 0)]
  else if let .infeasible r lower := outcome then
    let row := simplex.rows[r]!
    found := [(row.den.natAbs, row.basic, lower, ((if lower then lo else hi)[row.basic]!).getD 0)]
    for k in [0:row.vars.size] do
      let c := row.coeffs[k]!
      let v := row.vars[k]!
      let low := (0 < c) != lower
      found := (c.natAbs, v, low, ((if low then lo else hi)[v]!).getD 0) :: found
  else return (none, s)
  -- The sum is at most `-1`, or less, in which case some facts can be weakened.
  let mut slack : Int := found.foldl (init := -1) fun sum (w, _, low, b) =>
    if low then sum + w * b else sum - w * b
  let mut facts : List (Nat × Dom) := []
  let mut weights : List (Nat × Source) := []
  for (w, v, low, _) in found do
    let k := (if low then s.whyLo else s.whyHi)[v]!
    match k.kind with
    | .bound =>
      let b := a.bounds[k.index]!
      weights := (w, b.source) :: weights
      if let some (c, value) := b.condition then facts := (c, .bool value) :: facts
    | .cut =>
      let c := s.cuts[k.index]!
      weights := (w, c.source) :: weights
      facts := c.facts ++ facts
    | .bounded =>
      let b := a.bounded[k.index]!
      let I := (doms.getD b.node .any).itv
      let upper := (0 < b.scale) != low
      let steps := if slack ≤ 0 then 0 else slack / w
      slack := slack - steps * w
      let far := steps * b.scale.natAbs
      let bound := if upper then I.hi.getD 0 + far else I.lo.getD 0 - far
      weights := (w, .bound b.node bound upper) :: weights
      facts := (b.node, .num (if upper then .atMost bound else .atLeast bound)) :: facts
  return (some { facts, reason := .linear weights }, s)

/-- The variable for an expression that is not constant, and its scale. All its terms have
variables. -/
def row (s : Bounds) (a : Arithmetic) (x : Linear) : Nat × Int × Bounds :=
  let g : Int := x.divisor
  let terms : List (Nat × Int) :=
    (x.terms.map fun (t, c) => (a.varOf.getD t 0, c)).mergeSort fun s t => s.1 ≤ t.1
  let scale := if (terms.head?.map (·.2)).getD 1 < 0 then -g else g
  let terms : List (Nat × Int) := terms.map fun (v, c) => (v, c / scale)
  match terms with
  | [(v, 1)] => (v, scale, s)
  | _ => match s.rows[terms]? with
    | some v => (v, scale, s)
    | none =>
      let (v, simplex) := s.simplex.addRow terms
      (v, scale, { s with
        simplex, rows := s.rows.insert terms v, whyLo := s.whyLo.push 0, whyHi := s.whyHi.push 0 })

/-- The value of an expression in the solution that the simplex has. -/
def valueOf (s : Bounds) (a : Arithmetic) (x : Linear) : Rat :=
  match x with
  | { terms := [(t, 1)], const := 0 } => s.simplex.value[a.varOf.getD t 0]!
  | _ => x.terms.foldl (init := x.const) fun sum (t, c) =>
    sum + (c : Rat) * s.simplex.value[a.varOf.getD t 0]!

/-- The most cuts to keep. -/
def maxCuts : Nat := 5000

/-- Add an inequality, `e ≥ 0`, if the solution of the simplex `before` violates it. Returns
whether it does. -/
def addCut (s : Bounds) (a : Arithmetic) (before : Bounds) (source : Source)
    (facts : List (Nat × Dom)) (e : Linear) (time : Nat) (size : Nat := 1) : Bool × Bounds :=
  if e.terms.isEmpty || 0 ≤ before.valueOf a e then (false, s)
  else
    let (var, scale, s) := s.row a e
    let (lower, value) := Arithmetic.boundOf scale e.const
    let k := Cause.of .cut s.cuts.size
    let s := { s with
      cuts := s.cuts.push { source, facts, var, lower, value, size }
      cutsOf := facts.foldl (init := s.cutsOf) fun m (f : Nat × Dom) =>
        m.insert f.1 ((m.getD f.1 #[]).push k) }
    (true, s.tighten var lower value k time)

/-- The most inequalities to multiply by each other. -/
def maxFactors : Nat := 200

/-- The inequalities that hold in a cell among the bounds of factors and sums, and some others, given
as indices into `bounds`: where each comes from, the facts that it needs, and what is not
negative. -/
def factorsIn (a : Arithmetic) (linears : Array Linear) (doms : Array Dom) (sums others : Array Nat) :
    Array (Source × List (Nat × Dom) × Linear) := Id.run do
  let mut known := #[]
  for t in a.factors ++ sums do
    let I := doms[t]!.itv
    if let some l := I.lo then
      known := known.push
        (.bound t l false, [(t, .num (.atLeast l))], linears[t]!.sub { const := l })
    if let some h := I.hi then
      known := known.push
        (.bound t h true, [(t, .num (.atMost h))], ({ const := h } : Linear).sub linears[t]!)
  for k in others do
    let b := a.bounds[k]!
    match b.condition with
    | none => known := known.push (b.source, [], b.expression)
    | some (c, value) =>
      if doms[c]!.point? == some (if value then 1 else 0) then
        known := known.push (b.source, [(c, .bool value)], b.expression)
  return known.take maxFactors

/-- The pairs of inequalities whose product the solution of the simplex can violate, given the
products of two terms that are wrong in it. If all products of their terms are right, then so is the
product of the inequalities, because both hold. `name` stands for a term. -/
def suspects (known : Array (Source × List (Nat × Dom) × Linear)) (wrong : List (Nat × Nat))
    (name : Nat → Nat := id) : Array (Nat × Nat) := Id.run do
  if wrong.isEmpty then return #[]
  let mut having : Std.HashMap Nat (List Nat) := {}
  for i in [0:known.size] do
    for (t, _) in known[i]!.2.2.terms do
      having := having.alter (name t) fun is => some (i :: is.getD [])
  let mut pairs : Std.HashSet (Nat × Nat) := {}
  for (t, u) in wrong do
    for i in having.getD t [] do
      for j in having.getD u [] do pairs := pairs.insert (min i j, max i j)
  return pairs.toArray.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Add products of two inequalities that hold, where the solution of the simplex violates
them. Only those count in which every product of terms is a node. Returns whether there were
any. This is how it follows that `a * c ≤ b * c` if `a ≤ b` and `0 ≤ c`. -/
def multiply (s : Bounds) (a : Arithmetic) (p : Problem) (linears : Array Linear)
    (doms : Array Dom) (time : Nat) : Bool × Bounds := Id.run do
  let known := factorsIn a linears doms a.sumsOfFactors a.aboutFactors
  let before := s
  let mut s := s
  let mut found := false
  let mut wrong := []
  for q in a.products do
    if let ([(t, _)], [(u, _)]) := (q.first.terms, q.second.terms) then
      if let some node := a.pairs[(t, u)]? then
        let (x, y) := (before.valueOf a (.term t), before.valueOf a (.term u))
        if before.valueOf a (.term node) != x * y then wrong := (t, u) :: wrong
  for (i, j) in suspects known wrong do
    let (source, facts, x) := known[i]!
    let (source', facts', y) := known[j]!
    let some nodes := x.terms.foldr (init := some []) fun (t, _) nodes =>
      y.terms.foldr (init := nodes) fun (u, _) nodes => do return (← a.pairs[(t, u)]?) :: (← nodes)
      | continue
    let some e := x.times (productOf p linears nodes) y | continue
    let (new, s') := s.addCut a before (.times source source' nodes) (facts ++ facts') e time
    s := s'
    found := found || new
  return (found, s)

/-- Add inequalities about products that the solution of the simplex violates. Returns
whether there were any. -/
def cut (s : Bounds) (a : Arithmetic) (p : Problem) (sorts : Array (Option Srt))
    (linears : Array Linear) (doms : Array Dom) (time : Nat) : Bool × Bounds := Id.run do
  let mut s := s
  let mut found := false
  let get (t : Nat) : Dom := doms.getD t .any
  let fact (t : Nat) (k : Int) (upper : Bool) : Nat × Dom :=
    (t, .num (if upper then .atMost k else .atLeast k))
  let before := s
  for q in a.products do
    let (x, y) := (before.valueOf a q.first, before.valueOf a q.second)
    let z := before.valueOf a (.term q.node)
    if z == x * y then continue
    let upper := decide (x * y < z) -- whether an upper bound for the product is violated
    let (I, J) := ((get q.a).itv, (get q.b).itv)
    let mut sources : List (Source × List (Nat × Dom)) := []
    if let some k := I.point? then
      sources := [(.multiple q.node k true upper, [fact q.a k true, fact q.a k false])]
    else if let some m := J.point? then
      sources := [(.multiple q.node m false upper, [fact q.b m true, fact q.b m false])]
    else
      for upper₁ in [true, false] do
        let upper₂ := upper₁ != upper
        if let (some k, some m) := (if upper₁ then I.hi else I.lo, if upper₂ then J.hi else J.lo) then
          sources := (.corner q.node k m upper₁ upper₂, [fact q.a k upper₁, fact q.b m upper₂]) :: sources
    if !upper && q.first == q.second then sources := (.square q.node x.floor, []) :: sources
    for (source, facts) in sources do
      let some e := inequality p sorts linears get source | continue
      let (new, s') := s.addCut a before source facts e time
      s := s'
      found := found || new
  if found then return (true, s) else return s.multiply a p linears doms time

/-- Why a variable has a bound: a source with the facts that it needs, and its size. -/
def reasonOf (s : Bounds) (a : Arithmetic) (doms : Array Dom) (v : Nat) (low : Bool) :
    Source × List (Nat × Dom) × Nat :=
  let k := (if low then s.whyLo else s.whyHi)[v]!
  match k.kind with
  | .bound =>
    let b := a.bounds[k.index]!
    (b.source, (b.condition.map fun (c, value) => (c, .bool value)).toList, 1)
  | .cut =>
    let c := s.cuts[k.index]!
    (c.source, c.facts, c.size)
  | .bounded =>
    let b := a.bounded[k.index]!
    let I := (doms.getD b.node .any).itv
    let upper := (0 < b.scale) != low
    let bound := (if upper then I.hi else I.lo).getD 0
    (.bound b.node bound upper,
      [(b.node, .num (if upper then .atMost bound else .atLeast bound))], 1)

/-- The most sources in a cut, the most cuts to add at one time, and the bits of the numbers in the
row of one. -/
def maxCutSize : Nat := 60
def maxRowCuts : Nat := 10
def maxCutBits : Nat := 100

/-- Add Gomory's cuts, which the solution of the simplex violates because a variable is not an
integer in it. If `den * b = Σ c * x`, then add the inequalities `x - l ≥ 0` or `h - x ≥ 0` for the
bounds that the variables `x` are at, with weights that are `c` or `-c` modulo `den`. All
coefficients are then multiples of `den`, but the constant is not, so it can be rounded. -/
def cutRows (s : Bounds) (a : Arithmetic) (p : Problem) (sorts : Array (Option Srt))
    (linears : Array Linear) (doms : Array Dom) (time : Nat) : Bool × Bounds := Id.run do
  let before := s
  let t := before.simplex
  let mut s := s
  let mut added := 0
  let rows := (Array.range t.rows.size).filter fun r => t.value[t.rows[r]!.basic]!.den != 1
  let rows := rows.qsort fun i j => t.rows[i]!.vars.size < t.rows[j]!.vars.size
  for r in rows do
    if added ≥ maxRowCuts then break
    let row := t.rows[r]!
    if row.den.natAbs.log2 > maxCutBits then continue
    for negative in [false, true] do
      let mut (source, facts, size, possible) := (Source.zero, ([] : List (Nat × Dom)), 0, true)
      for k in [0:row.vars.size] do
        let v := row.vars[k]!
        let c := if negative then -row.coeffs[k]! else row.coeffs[k]!
        let (low, high) := (c % row.den, -c % row.den)
        if low == 0 then continue
        let atLow := t.lo[v]!.any fun l => t.value[v]! == (l : Rat)
        let atHigh := t.hi[v]!.any fun h => t.value[v]! == (h : Rat)
        if !atLow && !atHigh then
          possible := false
          break
        let useLow := atLow && (!atHigh || low ≤ high)
        let (source', facts', size') := before.reasonOf a doms v useLow
        source := .add (if useLow then low else high).toNat source' source
        facts := facts' ++ facts
        size := size + size'
      if !possible then break
      if size > maxCutSize then continue
      let some e := inequality p sorts linears (fun t => doms.getD t .any) source | continue
      let (new, s') := s.addCut a before source facts e.tighten time size
      s := s'
      if new then added := added + 1
  return (added > 0, s)

end Bounds

end Eremos.Cover
