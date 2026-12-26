import Eremos.Cover.Check
import Eremos.Cover.Differences
import Eremos.Cover.Graph
import Eremos.Cover.Simplex

/-!
# Linear arithmetic in a cell

Finds out whether the inequalities that a cell implies have a rational solution, and
if not, which weighted sum of them is a contradiction.

The variables of the simplex are the terms that are not sums, and the sums that are
compared with something. Divided by the common divisor of its coefficients, a sum has
integer values, so that its bounds can be rounded.

An inequality with real numbers is not rounded, and it can be strict. Its source is a `RealSource`,
and one of integers is `RealSource.integer`. A contradiction between integers alone is a sum of
integers.

Nothing here is proven: the checker adds up the inequalities again.
-/

namespace Eremos.Cover

/-- A bound on a variable of the simplex, which holds when a Boolean has some value. -/
structure Bound where
  source : RealSource
  condition : Option (Nat × Bool)
  var : Nat
  lower : Bool
  value : Limit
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
  source : RealSource
  facts : List (Nat × Dom)
  var : Nat
  lower : Bool
  value : Limit
  /-- What the source says is not negative. -/
  expression : Linear
  /-- How many other sources the source is made of. -/
  size : Nat := 1
deriving Inhabited

/-- A term for which `den * node = scale * var + const`, so that its domain bounds the variable. For
integers, `den` is `1`. -/
structure Bounded where
  node : Nat
  var : Nat
  scale : Int
  const : Int
  den : Nat := 1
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
  /-- Whether something is compared that has only one variable but is not that, such as `x + x`. Domains of
  terms may not say what this implies. -/
  repeated : Bool := false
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
  /-- The products and quotients of real numbers that are not linear. -/
  realProducts : Array Nat := #[]
  /-- Inequalities between real numbers that are false because of the products in them. Their
  conditions cannot hold. -/
  absurd : Array (RealSource × Option (Nat × Bool)) := #[]
  /-- The products of real terms, each with its factors, and all ways to split one in two. -/
  powers : Array (Nat × Monomial) := #[]
  factorings : Array (Nat × Nat × Nat) := #[]
  /-- The product of a term by itself, for the terms that have one. -/
  squares : Std.HashMap Nat Nat := {}
  /-- Products that no term and no inequality is about. They only matter if they are in a cut. -/
  spare : Std.HashSet Nat := {}
  rows : Std.HashMap (List (Nat × Int)) Nat := {}
  simplex : Simplex := {}
deriving Inhabited

namespace Arithmetic

/-- The variable for a term. `isReal` is whether it is a real number. -/
def term (a : Arithmetic) (t : Nat) (isReal : Bool := false) : Nat × Arithmetic :=
  match a.varOf[t]? with
  | some v => (v, a)
  | none =>
    let (v, simplex) := a.simplex.addVar isReal
    (v, { a with simplex, termOf := a.termOf.push (some t), varOf := a.varOf.insert t v })

/-- An expression that is not constant, as `scale * var + const`. -/
def row (a : Arithmetic) (sorts : Array (Option Srt)) (x : Linear) : Nat × Int × Arithmetic := Id.run do
  let mut a := a
  let mut terms := []
  for (t, c) in x.terms do
    let (v, a') := a.term t (sorts[t]! == some .real)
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
def boundOf (scale const : Int) : Bool × Limit :=
  let bound := const / scale.natAbs
  if 0 < scale then (true, { value := (-bound : Int) }) else (false, { value := bound })

/-- The same for a variable that need not be an integer, and `x > 0` if `strict`. -/
def realBoundOf (scale const : Int) (strict : Bool) : Bool × Limit :=
  (0 < scale, { value := mkRat (if 0 < scale then -const else const) scale.natAbs, strict })

/-- Add the bound that a source gives when a Boolean has some value. `known` has the values that other
terms always have. -/
def addBound (a : Arithmetic) (p : Problem) (sorts : Array (Option Srt)) (linears : Array Linear) (source : Source)
    (condition : Option (Nat × Bool)) (known : Nat → Dom := fun _ => .any) : Arithmetic :=
  let get (t : Nat) : Dom := match condition with
    | some (c, b) => if c == t then .bool b else known t
    | none => known t
  match inequality p sorts linears get source with
  | none => a
  | some x =>
    if x.terms.isEmpty then a
    else
      -- scale * var + const ≥ 0
      let (var, scale, a) := a.row sorts x
      let (lower, value) := boundOf scale x.const
      let b := { source := .integer source, condition, var, lower, value, expression := x }
      { a with bounds := a.bounds.push b }

/-- The same for a source about real numbers. -/
def addRealBound (a : Arithmetic) (p : Problem) (g : Graph) (source : RealSource)
    (condition : Option (Nat × Bool)) (known : Nat → Dom := fun _ => .any) : Arithmetic :=
  let get (t : Nat) : Dom := match condition with
    | some (c, b) => if c == t then .bool b else known t
    | none => known t
  match realInequality p g.sorts g.linears g.quotients get source with
  | none => a
  | some x =>
    let { sum := x, strict } := x.round g.sorts
    let x := g.flattenSum x
    if x.terms.isEmpty then
      if x.const < 0 || x.const == 0 && strict then { a with absurd := a.absurd.push (source, condition) }
      else a
    else
      let (var, scale, a) := a.row g.sorts x
      let (lower, value) := if a.simplex.isReal[var]! then realBoundOf scale x.const strict
        else boundOf scale x.const
      { a with
        bounds := a.bounds.push { source, condition, var, lower, value, expression := x }
        spare := x.terms.foldl (fun s (t, _) => s.erase t) a.spare }

/-- Let the domain of the node `t`, which is a sum, bound that sum. -/
def bindSum (a : Arithmetic) (sorts : Array (Option Srt)) (linears : Array Linear) (t : Nat) :
    Arithmetic :=
  let (var, scale, a) := a.row sorts linears[t]!
  { a with bounded := a.bounded.push { node := t, var, scale, const := linears[t]!.const } }

/-- All ways to split a product in two, of which there are nodes for both. Each comes once. -/
def factoringsOf (g : Graph) (i : Nat) (m : Monomial) : List (Nat × Nat × Nat) :=
  let powers := m.eraseDups.map fun t => (t, m.count t)
  let parts : List (Monomial × Monomial) := powers.foldr (init := [([], [])]) fun (t, n) parts =>
    (List.range (n + 1)).flatMap fun k => parts.map fun (u, w) =>
      (List.replicate k t ++ u, List.replicate (n - k) t ++ w)
  parts.filterMap fun (u, w) => do
    guard (!u.isEmpty && !w.isEmpty && compare u w != .gt)
    return (i, ← g.monomial? u, ← g.monomial? w)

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
    if p.nodes[i]!.op matches .le | .realLe | .eq then
      let isRepeated (b : Nat) : Bool := match sorts[b]! with
        | some .int => linears[b]!.terms matches [_] && linears[b]!.terms != [(b, 1)]
        | some .real => g.quotients[b]!.sum.terms matches [_] && g.quotients[b]! != .term b
        | _ => false
      if !a.repeated && p.nodes[i]!.args.any isRepeated then a := { a with repeated := true }
    match p.nodes[i]! with
    | ⟨.le, _⟩ | ⟨.wordLt, _⟩ =>
      if p.nodes[i]!.op matches .le then a := { a with comparisons := a.comparisons.push i }
      a := a.addBound p sorts linears (source true) (some (i, true))
      a := a.addBound p sorts linears (source true) (some (i, false))
    | ⟨.eq, [b, _]⟩ =>
      if sorts[b]! == some .int then a := { a with equations := a.equations.push i }
      if isNumber b then
        for upper in [true, false] do a := a.addBound p sorts linears (source upper) (some (i, true))
      else if sorts[b]! == some .real then
        for upper in [true, false] do a := a.addRealBound p g (.relation i upper) (some (i, true))
    | ⟨.realLe, _⟩ =>
      for value in [true, false] do a := a.addRealBound p g (.relation i true) (some (i, value))
    | ⟨.floor, _⟩ =>
      for upper in [true, false] do a := a.addRealBound p g (.relation i upper) none
    | ⟨.ite, [c, _, _]⟩ =>
      if isNumber i then
        for value in [true, false] do
          for upper in [true, false] do a := a.addBound p sorts linears (source upper) (some (c, value))
      else if sorts[i]! == some .real then
        for value in [true, false] do
          for upper in [true, false] do
            a := a.addRealBound p g (.relation i upper) (some (c, value))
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
          unless linears[t]!.terms.isEmpty || linears[t]! == .term t do a := a.bindSum sorts linears t
    if p.nodes[i]!.op matches .realMul | .realDiv then
      if g.quotients[i]! == .term i then
        a := { a with realProducts := a.realProducts.push i }
        for t in i :: p.nodes[i]!.args do
          for (u, _) in (g.flatten g.quotients[t]!).sum.terms do
            a := (a.term u (sorts[u]! == some .real)).2
    let several := !(linears[i]!.terms matches [] | [_])
    if several && isNumber i then a := { a with sums := a.sums.push i }
  if a.powers.size < g.powers.size then
    let factorings := g.powers.flatMap fun (i, m) => (factoringsOf g i m).toArray
    a := { a with
      powers := g.powers, factorings
      squares := factorings.foldl (init := {}) fun s (i, u, w) => if u == w then s.insert u i else s
      spare := g.completed.fold (init := {}) fun s i =>
        if a.varOf.contains i && !a.spare.contains i then s else s.insert i }
    for (i, m) in g.powers do
      for t in i :: m do a := (a.term t (sorts[t]! == some .real)).2
    for (_, u, w) in a.factorings do
      for t in [u, w] do a := (a.term t (sorts[t]! == some .real)).2
  for i in g.splits.extract a.splits do a := a.bindSum sorts linears i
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
    if sorts[t]! == some .real then
      for (u, _) in (g.flatten g.quotients[t]!).sum.terms do
        a := (a.term u (sorts[u]! == some .real)).2
        a := { a with spare := a.spare.erase u }
    else for (u, _) in linears[t]!.terms do a := (a.term u).2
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
  old : Option Limit
  why : Nat
  /-- Where the entry for the bound before is, plus one, or `0`. -/
  before : Nat := 0
deriving Inhabited

/-- The bounds that hold in the current cell. -/
structure Bounds where
  simplex : Simplex := {}
  /-- What finds solutions instead of the simplex as long as all rows are differences. Then the bounds in
  `simplex` are right, but the values only after `sync`. -/
  differences : Differences := {}
  /-- The variable for each expression, as in `Arithmetic.rows`. -/
  rows : Std.HashMap (List (Nat × Int)) Nat := {}
  cuts : Array Cut := #[]
  /-- The cuts with a fact about each term. -/
  cutsOf : Std.HashMap Nat (Array Cause) := {}
  /-- Where each bound comes from. -/
  whyLo : Array Cause := #[]
  whyHi : Array Cause := #[]
  replaced : Array Replaced := #[]
  /-- For each lower bound (`2 * v + 1`) and upper bound (`2 * v`), where its last entry in `replaced`
  is, plus one, or `0`. -/
  last : Array Nat := #[]
  /-- How much of the search's trail has been looked at. -/
  seen : Nat := 0
  /-- A variable whose bounds contradict each other. -/
  clash : Option Nat := none
deriving Inhabited

namespace Bounds

/-- Give the simplex the values that solve the bounds on differences. -/
def sync (s : Bounds) : Bounds :=
  if s.differences.enabled then
    { s with simplex := s.simplex.setValues s.differences.valueAt }
  else s

/-- Use the simplex from here on. -/
def leaveDifferences (s : Bounds) : Bounds :=
  { s with
    differences := { enabled := false }
    simplex := (s.simplex.setValues s.differences.valueAt).evaluateRows.recheck }

/-- Take note of the variables of the simplex that are new. If one of them is a sum that is not a
difference, use the simplex from here on. -/
def addDifferences (s : Bounds) : Bounds := Id.run do
  let mut s := s
  for v in [s.differences.left.size:s.simplex.rowOf.size] do
    if !s.differences.enabled then break
    let ends : Option (Option (Nat × Nat)) := match s.simplex.rowOf[v]! with
      | none => some none
      | some r =>
        let row := s.simplex.rows[r]!
        if row.den != 1 then none
        else if row.coeffs == #[1, -1] then some (some (row.vars[0]!, row.vars[1]!))
        else if row.coeffs == #[-1, 1] then some (some (row.vars[1]!, row.vars[0]!))
        else none
    match ends with
    | some ends => s := { s with differences := s.differences.add ends }
    | none => s := s.leaveDifferences
  return s

/-- Replace a bound. If `tighter`, the solution may violate it. -/
def putBound (s : Bounds) (v : Nat) (lower : Bool) (b : Option Limit) (tighter : Bool) : Bounds :=
  let { simplex, differences, .. } := s
  let s := { s with simplex := {}, differences := { enabled := false } }
  if differences.enabled then
    let simplex := simplex.putBound v lower b
    let differences := differences.setBound simplex v lower b tighter
    let isRight := differences.enabled
    let s := { s with simplex, differences }
    if isRight then s else s.leaveDifferences
  else match b, tighter with
    | some b, true => { s with simplex := simplex.setBound v lower b }
    | _, _ => { s with simplex := simplex.putBound v lower b }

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
  let a := { a with simplex := {}, rows := {} }
  let s := { s with simplex, rows, whyLo := grow s.whyLo, whyHi := grow s.whyHi }.addDifferences
  let linear := a.products.isEmpty && a.realProducts.isEmpty && a.powers.isEmpty && shared.isEmpty
  (a, if linear || !s.differences.enabled then s else s.leaveDifferences, new)

/-- Go back to when the search's trail had the length `time`. -/
def backtrack (s : Bounds) (time : Nat) : Bounds := Id.run do
  let mut s := { s with seen := min s.seen time, clash := none }
  while (s.replaced.back?.any (time < ·.time)) do
    let r := s.replaced.back!
    s := { s with replaced := s.replaced.pop }
    s := s.putBound r.var r.lower r.old false
    s := if r.lower then { s with whyLo := s.whyLo.set! r.var r.why }
      else { s with whyHi := s.whyHi.set! r.var r.why }
    let place := if r.lower then 2 * r.var + 1 else 2 * r.var
    s := { s with last := s.last.set! place r.before }
  return s

def tighten (s : Bounds) (v : Nat) (lower : Bool) (b : Limit) (why time : Nat) : Bounds :=
  let old := if lower then s.simplex.lo[v]! else s.simplex.hi[v]!
  if old.any fun o => if lower then b.below o else b.above o then s
  else
    let empty := if lower then Span.isEmpty ⟨some b, s.simplex.hi[v]!⟩
      else Span.isEmpty ⟨s.simplex.lo[v]!, some b⟩
    let clash := if empty then some v else s.clash
    let oldWhy := if lower then s.whyLo[v]! else s.whyHi[v]!
    let place := if lower then 2 * v + 1 else 2 * v
    let last := if place < s.last.size then s.last
      else s.last ++ Array.replicate (2 * s.whyLo.size - s.last.size) 0
    let before := last[place]!
    let s := { s with
      replaced := s.replaced.push { time, var := v, lower, old, why := oldWhy, before }, clash }
    let s := { s with last := last.set! place s.replaced.size }
    let s := if lower then { s with whyLo := s.whyLo.set! v why }
      else { s with whyHi := s.whyHi.set! v why }
    s.putBound v lower (some b) true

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
    let positive := 0 < b.scale
    match doms.getD b.node .any with
    | .real S =>
      let limit (l : Limit) (upper : Bool) : Limit :=
        let q := (b.den * l.value - b.const) / b.scale
        if s.simplex.isReal[b.var]! then { l with value := q }
        else
          let l : Limit := { l with value := q }
          { value := ((if upper == positive then Span.greatest l else Span.least l : Int) : Rat) }
      let s := match S.lo with
        | some l => s.tighten b.var positive (limit l false) k time
        | none => s
      match S.hi with
      | some h => s.tighten b.var (!positive) (limit h true) k time
      | none => s
    | d =>
      let I := d.itv
      -- scale * var + const is at least I.lo and at most I.hi.
      let g : Int := b.scale.natAbs
      let s := match I.lo with
        | some l =>
          let l := -((b.const - l) / g)
          s.tighten b.var positive { value := (if positive then l else -l : Int) } k time
        | none => s
      match I.hi with
      | some h =>
        let h := (h - b.const) / g
        s.tighten b.var (!positive) { value := (if positive then h else -h : Int) } k time
      | none => s

/-- Why some bounds contradict each other. Each has a weight and is the lower one of a variable or
not. A source gives a multiple of what a bound says, so the weights are divided by that. -/
def refuteReal (s : Bounds) (a : Arithmetic) (g : Graph) (doms : Array Dom)
    (found : List (Nat × Nat × Bool)) : Refutation := Id.run do
  let mut facts : List (Nat × Dom) := []
  let mut sources : List (Nat × Nat × RealSource) := []
  for (w, v, low) in found do
    let k := (if low then s.whyLo else s.whyHi)[v]!
    match k.kind with
    | .bound =>
      let b := a.bounds[k.index]!
      sources := (w, b.expression.divisor, b.source) :: sources
      if let some (c, value) := b.condition then facts := (c, .bool value) :: facts
    | .cut =>
      let c := s.cuts[k.index]!
      sources := (w, c.expression.divisor, c.source) :: sources
      facts := c.facts ++ facts
    | .bounded =>
      let b := a.bounded[k.index]!
      let upper := (0 < b.scale) != low
      match doms.getD b.node .any with
      | .real S =>
        let l := (if upper then S.hi else S.lo).getD { value := 0 }
        let x := (Positive.compare upper g.quotients[b.node]! (.const l.value) l.strict).round g.sorts
        sources := (w, (g.flattenSum x.sum).divisor, .bound b.node l upper) :: sources
        facts := (b.node, .real (if upper then ⟨none, some l⟩ else ⟨some l, none⟩)) :: facts
      | d =>
        let bound := (if upper then d.itv.hi else d.itv.lo).getD 0
        sources := (w, b.scale.natAbs, .integer (.bound b.node bound upper)) :: sources
        facts := (b.node, .num (if upper then .atMost bound else .atLeast bound)) :: facts
  -- The checker divides what is about integers alone.
  let factor : Nat × RealSource → Nat := fun
    | (_, .integer _) => 1
    | (d, _) => max d 1
  let all := sources.foldl (init := 1) fun n (_, d) => n.lcm (factor d)
  let weights := sources.map fun (w, d) => (w * (all / factor d), d.2)
  -- With products, the terms may only cancel out in the polynomials.
  let linear := g.powers.isEmpty ||
    (combineReal { nodes := g.nodes, asserts := #[] } g.sorts g.linears g.quotients (doms.getD · .any)
      weights).isFalse
  return { facts, reason := if linear then .real weights else .product weights }

/-- Look for a solution, with at most `fuel` pivots, or for bounds that contradict each other: each has a
weight, its variable, and whether it is the lower one. -/
def contradiction (s : Bounds) (fuel : Nat) : List (Nat × Nat × Bool) × Bounds := Id.run do
  let mut s := s
  let mut cycle : List Nat := []
  if s.differences.enabled && s.clash.isNone then
    let { differences, .. } := s
    s := { s with differences := { enabled := false } }
    let (outcome, d, work) := differences.solve
    s := { s with differences := d, simplex := { s.simplex with work := s.simplex.work + work } }
    match outcome with
    | .feasible => return ([], s)
    | .cycle bounds => cycle := bounds
    | .tooLarge => s := s.leaveDifferences
  let (outcome, simplex) :=
    if s.clash.isSome || !cycle.isEmpty then (.limit, s.simplex) else s.simplex.solve fuel
  s := { s with simplex }
  if let some v := s.clash then return ([(1, v, true), (1, v, false)], s)
  if !cycle.isEmpty then return (cycle.map fun k => (1, k / 2, k % 2 == 1), s)
  let .infeasible r lower := outcome | return ([], s)
  let row := simplex.rows[r]!
  let mut found := [(row.den.natAbs, row.basic, lower)]
  for k in [0:row.vars.size] do
    let c := row.coeffs[k]!
    found := (c.natAbs, row.vars[k]!, (0 < c) != lower) :: found
  return (found, s)

/-- Whether the inequalities have a solution, with at most `fuel` pivots. -/
def check (s : Bounds) (a : Arithmetic) (g : Graph) (doms : Array Dom) (fuel : Nat) :
    Option Refutation × Bounds := Id.run do
  let (found, s) := s.contradiction fuel
  if found.isEmpty then return (none, s)
  let (lo, hi) := (s.simplex.lo, s.simplex.hi)
  let number (l : Option Limit) : Int := (l.map (·.value.num)).getD 0
  let found := found.map fun (w, v, low) => (w, v, low, number (if low then lo else hi)[v]!)
  let isInteger : Nat × Nat × Bool × Int → Bool := fun (_, v, low, _) =>
    let k := (if low then s.whyLo else s.whyHi)[v]!
    match k.kind with
    | .bound => (a.bounds[k.index]!.source matches .integer _)
    | .cut => (s.cuts[k.index]!.source matches .integer _)
    | .bounded => !(doms.getD a.bounded[k.index]!.node .any matches .real _)
  if !found.all isInteger then
    return (some (s.refuteReal a g doms (found.map fun (w, v, low, _) => (w, v, low))), s)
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
      if let .integer source := b.source then weights := (w, source) :: weights
      if let some (c, value) := b.condition then facts := (c, .bool value) :: facts
    | .cut =>
      let c := s.cuts[k.index]!
      if let .integer source := c.source then weights := (w, source) :: weights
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

/-- A bound in a contradiction. -/
structure Used where
  weight : Nat
  var : Nat
  lower : Bool
  value : Limit
  why : Cause
  /-- Where in `replaced` the bound before it is, plus one, or `0`. -/
  before : Nat
deriving Inhabited

/-- Replace bounds that contradict each other by older ones for the same variables, as long as they still
do. The first bounds of a problem hold always, so that they need no condition, and it is best to have
as many of these as possible. What is left is used for bounds that are newer. The bounds in `fixed`
are assumed and stay as they are. -/
def weaken (s : Bounds) (found : List (Nat × Nat × Bool)) (fixed : List Used := []) : Array Used := Id.run do
  let here : List Used := found.filterMap fun (weight, var, lower) => do
    let value ← if lower then s.simplex.lo[var]! else s.simplex.hi[var]!
    return { weight, var, lower, value, why := (if lower then s.whyLo else s.whyHi)[var]!
             before := s.last.getD (if lower then 2 * var + 1 else 2 * var) 0 }
  let mut all := (fixed ++ here).toArray
  -- The lower bounds together are more than the upper ones by this much.
  let mut rest : Rat := 0
  for b in all do
    let x := Rational.mul b.weight b.value.value
    rest := if b.lower then Rational.add rest x else Rational.add rest (-x)
  if rest ≤ 0 then return all
  -- How much it costs to go back to a value.
  let cost (b : Used) (l : Limit) : Rat :=
    Rational.mul b.weight (if b.lower then Rational.add b.value.value (-l.value)
      else Rational.add l.value (-b.value.value))
  -- The first bound of a variable that depends on nothing, if there is one.
  let mut oldest : Array (Rat × Nat × Used) := #[]
  for k in [0:all.size] do
    let b := all[k]!
    let mut place := b.before
    let mut best : Option Used := none
    while place != 0 do
      let r := s.replaced[place - 1]!
      if let some old := r.old then
        best := some { b with value := old, why := r.why, before := r.before }
      place := r.before
    if let some o := best then oldest := oldest.push (cost b o.value, k, o)
  for (c, k, o) in oldest.qsort (fun x y => x.1 < y.1) do
    if c < rest then
      rest := Rational.add rest (-c)
      all := all.set! k o
  -- One step at a time for the others, the newest first.
  let time (b : Used) : Nat := if b.before == 0 then 0 else s.replaced[b.before - 1]!.time
  let order := (Array.range all.size).qsort fun i j => time all[i]! > time all[j]!
  for k in order do
    for _ in [0:20] do
      let b := all[k]!
      if b.before == 0 then break
      let r := s.replaced[b.before - 1]!
      let some old := r.old | break
      let c := cost b old
      if rest ≤ c then break
      rest := Rational.add rest (-c)
      all := all.set! k { b with value := old, why := r.why, before := r.before }
  return all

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
      let s := { s with
        simplex, rows := s.rows.insert terms v, whyLo := s.whyLo.push 0, whyHi := s.whyHi.push 0 }
      (v, scale, s.addDifferences)

/-- The value of an expression in the solution that the simplex has. -/
def valueOf (s : Bounds) (a : Arithmetic) (x : Linear) : Rat :=
  match x with
  | { terms := [(t, 1)], const := 0 } => s.simplex.valueAt (a.varOf.getD t 0)
  | _ => x.terms.foldl (init := x.const) fun sum (t, c) =>
    Rational.add sum (Rational.mul c (s.simplex.valueAt (a.varOf.getD t 0)))

/-- The same for an expression with a denominator. -/
def realValueOf (s : Bounds) (a : Arithmetic) (x : Quotient) : Rat := s.valueOf a x.sum / x.den

/-- The most cuts to keep. -/
def maxCuts : Nat := 5000

/-- Add an inequality, `e ≥ 0`, or `e > 0` if `strict`, if the solution of the simplex `before`
violates it. Returns whether it does. -/
def addCut (s : Bounds) (a : Arithmetic) (before : Bounds) (source : RealSource)
    (facts : List (Nat × Dom)) (e : Linear) (time : Nat) (size : Nat := 1)
    (strict : Bool := false) : Bool × Bounds :=
  let value := before.valueOf a e
  if e.terms.isEmpty || 0 < value || value == 0 && !strict then (false, s)
  else
    let (var, scale, s) := s.row a e
    let (lower, value) := if s.simplex.isReal[var]! then Arithmetic.realBoundOf scale e.const strict
      else Arithmetic.boundOf scale e.const
    let k := Cause.of .cut s.cuts.size
    let s := { s with
      cuts := s.cuts.push { source, facts, var, lower, value, expression := e, size }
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
    let .integer source := b.source | continue
    match b.condition with
    | none => known := known.push (source, [], b.expression)
    | some (c, value) =>
      if doms[c]!.point? == some (if value then 1 else 0) then
        known := known.push (source, [(c, .bool value)], b.expression)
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
    let (new, s') := s.addCut a before (.integer (.times source source' nodes)) (facts ++ facts') e time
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
      let (new, s') := s.addCut a before (.integer source) facts e time
      s := s'
      found := found || new
  if found then return (true, s) else return s.multiply a p linears doms time

/-- Products and quotients of real numbers are linear when an argument has one value. Add that, where
the solution of the simplex violates it. Returns whether there was any. -/
def cutReal (s : Bounds) (a : Arithmetic) (p : Problem) (g : Graph) (doms : Array Dom) (time : Nat) :
    Bool × Bounds := Id.run do
  let before := s
  let mut s := s
  let mut found := false
  let get (t : Nat) : Dom := doms.getD t .any
  for i in a.realProducts do
    let ⟨op, [b, c]⟩ := p.nodes[i]! | continue
    let first := op matches .realMul && (get b).span.point?.isSome
    let t := if first then b else c
    let some k := (get t).span.point? | continue
    let facts := (get t).facts.map ((t, ·))
    for upper in [true, false] do
      let source : RealSource := .multiple i k first upper
      let some x := realInequality p g.sorts g.linears g.quotients get source | continue
      let (new, s') := s.addCut a before source facts (g.flattenSum x.sum) time
      s := s'
      found := found || new
  return (found, s)

/-- Why a variable has a bound: a source with the facts that it needs, and its size, if these are
integers. -/
def reasonOf (s : Bounds) (a : Arithmetic) (doms : Array Dom) (v : Nat) (low : Bool) :
    Option (Source × List (Nat × Dom) × Nat) :=
  let k := (if low then s.whyLo else s.whyHi)[v]!
  match k.kind with
  | .bound =>
    let b := a.bounds[k.index]!
    match b.source with
    | .integer source =>
      some (source, (b.condition.map fun (c, value) => (c, .bool value)).toList, 1)
    | _ => none
  | .cut =>
    let c := s.cuts[k.index]!
    match c.source with
    | .integer source => some (source, c.facts, c.size)
    | _ => none
  | .bounded =>
    let b := a.bounded[k.index]!
    let d := doms.getD b.node .any
    let upper := (0 < b.scale) != low
    match if upper then d.itv.hi else d.itv.lo with
    | some bound => some (.bound b.node bound upper,
        [(b.node, .num (if upper then .atMost bound else .atLeast bound))], 1)
    | none => none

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
  let rows := (Array.range t.rows.size).filter fun r =>
    let row := t.rows[r]!
    t.value[row.basic]!.den != 1 && !t.isReal[row.basic]! && !row.vars.any (t.isReal[·]!)
  let rows := rows.toList.mergeSort fun i j => t.rows[i]!.vars.size ≤ t.rows[j]!.vars.size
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
        let atLow := t.lo[v]!.any fun l => t.value[v]! == l.value
        let atHigh := t.hi[v]!.any fun h => t.value[v]! == h.value
        if !atLow && !atHigh then
          possible := false
          break
        let useLow := atLow && (!atHigh || low ≤ high)
        let some (source', facts', size') := before.reasonOf a doms v useLow
          | possible := false
            break
        source := .add (if useLow then low else high).toNat source' source
        facts := facts' ++ facts
        size := size + size'
      if !possible then break
      if size > maxCutSize then continue
      let some e := inequality p sorts linears (fun t => doms.getD t .any) source | continue
      let (new, s') := s.addCut a before (.integer source) facts e.tighten time size
      s := s'
      if new then added := added + 1
  return (added > 0, s)

end Bounds

end Eremos.Cover
