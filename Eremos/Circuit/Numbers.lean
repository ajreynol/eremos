import Eremos.Circuit.Clauses
import Eremos.Circuit.Plan
import Eremos.Cover.Arithmetic

/-!
# Sums of numbers in the search for a model of clauses

To the clauses, a comparison of numbers is an input. Here is what its value says about these: a bound
on a sum. If the bounds that hold contradict each other, then so do the comparisons, and a clause says
so. The search calls this whenever it has followed what its guesses imply.

`Cover.Bounds` finds the contradiction and the reason for it, with the simplex method, or with a graph
as long as all sums are differences. Nothing here is proven. The checker of a refutation repeats the
reason (`Fact.cell`).
-/

namespace Eremos.Circuit

open Cover (Arithmetic Bounds Graph Reason)

/-! ## The clause that a fact stands for -/

/-- The clause of a fact about numbers if the fact is right, and those of any other fact. -/
def Fact.claims (t : Context) (b : Build) : Fact → List Clause
  | cell parts _ => ((parts.mapM fun (i, v) => literalOf b i !v).map List.toArray).toList
  | law _ parts => ((parts.mapM fun (i, v) => literalOf b i v).map List.toArray).toList
  | f => f.clauses t b

/-! ## What is known -/

/-- A comparison as an upper bound of a variable. -/
structure Step.Bound where
  /-- The node of the comparison. -/
  node : Nat
  /-- The value of the node with which it is an upper bound. With the other one, it is a lower one. -/
  value : Bool
  limit : Limit
  /-- The indices of both bounds in `Arithmetic.bounds`. -/
  upper : Nat
  lower : Nat
deriving Inhabited

structure Numbers where
  /-- Whether there is anything to do. -/
  isActive : Bool := false
  graph : Graph := {}
  /-- The values that each node can have, whatever the inputs are. -/
  ranges : Array Dom := #[]
  arithmetic : Arithmetic := {}
  bounds : Bounds := {}
  /-- For each literal, the bounds that hold if it is true, as indices into `Arithmetic.bounds`. -/
  uses : Array (Array Nat) := #[]
  /-- For each node that a bound depends on, the literal that says that it is true. -/
  literals : Std.HashMap Nat Nat := {}
  /-- For each variable of the simplex, the comparisons that bound it. -/
  steps : Array (Array Step.Bound) := #[]
  /-- For each variable of the clauses that is a comparison, a bound that holds if it is true, plus
  one. -/
  guides : Array Nat := #[]
  /-- How much of the trail has been looked at. -/
  seen : Nat := 0
  /-- Whether the last search for values was not finished. -/
  isOpen : Bool := false
  /-- The clauses that were found, and why they hold. -/
  lemmas : Array (Clause × Fact) := #[]
deriving Inhabited

namespace Numbers

/-! ## Reasons -/

/-- Why some bounds contradict each other, each with a weight. -/
private def reasonOf (a : Arithmetic) (all : List (Nat × Nat)) : Reason :=
  let sources := all.map fun (w, k) => (w, a.bounds[k]!.expression.divisor, a.bounds[k]!.source)
  let integers := sources.filterMap fun
    | (w, _, .integer source) => some (w, source)
    | _ => none
  if integers.length == sources.length then .linear integers
  else
    -- What is about integers alone is divided by the checker.
    let factor : Nat × RealSource → Nat := fun
      | (_, .integer _) => 1
      | (d, _) => max d 1
    let common := sources.foldl (init := 1) fun n (_, s) => n.lcm (factor s)
    .real (sources.map fun (w, s) => (w * (common / factor s), s.2))

/-- The literal that says that a node has a value. -/
private def literalFor (n : Numbers) (node : Nat) (value : Bool) : Nat :=
  let l := n.literals.getD node 0
  if value then l else l ^^^ 1

/-! ## New comparisons -/

/-- The value of a bound comes before the other one. A strict upper bound is less. -/
private def isLess (x y : Step.Bound) : Bool :=
  x.limit.value < y.limit.value ||
    x.limit.value == y.limit.value && x.limit.strict && !y.limit.strict

/-- That a number is at most `4` implies that it is at most `7`. The comparisons of a variable, which are in order,
give a clause for each two neighbors, of which one is new. -/
private def chain (a : Arithmetic) (steps : Array Step.Bound) (first : Nat) : Array Fact := Id.run do
  let mut all := #[]
  for k in [1:steps.size] do
    let (x, y) := (steps[k - 1]!, steps[k]!)
    let implies (x y : Step.Bound) : Fact :=
      .cell [(x.node, x.value), (y.node, !y.value)] [reasonOf a [(1, x.upper), (1, y.lower)]]
    if x.upper ≥ first || y.upper ≥ first then
      all := all.push (implies x y)
      if !isLess x y then all := all.push (implies y x)
  return all

/-- The values that a number can have, given those of its arguments. -/
private def rangeOf (ranges : Array Dom) (i : Nat) (n : Node) (sort : Option Srt) : Dom :=
  match sort with
  | some .int | some .real =>
    let start := Cover.domOfSort sort
    (implied (fun t => if t == i then start else ranges.getD t .any) i n).foldl (init := start) fun d (t, e) =>
      if t == i then d.meet e else d
  | _ => .any

/-- What an atom says about its arguments: laws, and bounds on sums. `atoms` are nodes that the search
gives a value to or that are numbers, and `nodes` are all nodes. Also returns facts to add. -/
def extend (n : Numbers) (nodes : Array Node) (atoms : Array Nat) (b : Build)
    (hasNumbers : Bool := false) : Array Fact × Numbers := Id.run do
  let { isActive, graph, ranges, arithmetic := a, bounds := s, uses, literals, steps, guides, lemmas,
        .. } := n
  if !isActive && atoms.isEmpty && !hasNumbers then return (#[], n)
  let start := graph.nodes.size
  let g := (nodes.extract start).foldl (·.push ·) graph
  let p : Problem := { nodes := g.nodes, asserts := #[] }
  let mut ranges := ranges
  for i in [start:nodes.size] do ranges := ranges.push (rangeOf ranges i nodes[i]! g.sorts[i]!)
  let mut facts := #[]
  let first := a.bounds.size
  let mut a := { a with simplex := s.simplex, rows := s.rows }
  let mut s := { s with simplex := {}, rows := {} }
  let mut literals := literals
  let mut comparisons := #[]
  for i in atoms do
    let count := a.bounds.size
    let bound (a : Arithmetic) (upper : Bool) (condition : Option (Nat × Bool)) : Arithmetic :=
      match nodes[i]! with
      | ⟨.realLe, _⟩ | ⟨.floor, _⟩ | ⟨.realAdd, _⟩ => a.addRealBound p g (.relation i upper) condition
      | ⟨.eq, x :: _⟩ | ⟨.ite, [_, x, _]⟩ =>
        if g.sorts[x]! == some .real then a.addRealBound p g (.relation i upper) condition
        else a.addBound p g.sorts g.linears (.relation i upper) condition
      | _ => a.addBound p g.sorts g.linears (.relation i upper) condition
    match nodes[i]! with
    | ⟨.le, [x, y]⟩ | ⟨.realLe, [x, y]⟩ =>
      for v in [true, false] do a := bound a true (some (i, v))
      if a.bounds.size == count + 2 then comparisons := comparisons.push (i, count)
      else
        -- The difference is a number.
        let d := if g.sorts[x]! == some .real then
            (g.quotients[y]!.add (g.quotients[x]!.scale (-1))).sum.const
          else g.linears[y]!.const - g.linears[x]!.const
        facts := facts.push (.law i [(i, decide (0 ≤ d))])
    | ⟨.eq, [x, y]⟩ =>
      for upper in [true, false] do a := bound a upper (some (i, true))
      let op : Op := if g.sorts[x]! == some .real then .realLe else .le
      if let (some j, some k) := (g.index[(⟨op, [x, y]⟩ : Node)]?, g.index[(⟨op, [y, x]⟩ : Node)]?) then
        facts := ((facts.push (.law i [(i, true), (j, false), (k, false)])).push
          (.law i [(j, true), (i, false)])).push (.law i [(k, true), (i, false)])
      if g.nodes[x]!.op matches .mul && g.polynomials[x]! == g.polynomials[y]! then
        facts := facts.push (.law i [(i, true)])
    | ⟨.ite, [c, _, _]⟩ =>
      for v in [true, false] do
        for upper in [true, false] do a := bound a upper (some (c, v))
    | ⟨.div _, _⟩ | ⟨.floor, _⟩ => for upper in [true, false] do a := bound a upper none
    | ⟨.add, _⟩ =>
      if g.linears[i]! == .term i then for upper in [true, false] do a := bound a upper none
    | ⟨.realAdd, _⟩ =>
      if g.quotients[i]! == .term i then for upper in [true, false] do a := bound a upper none
    | ⟨.mod k, [x]⟩ =>
      let sum := do
        let u ← g.index[(⟨.mul, [← g.index[(⟨.int (-k), []⟩ : Node)]?,
          ← g.index[(⟨.div k, [x]⟩ : Node)]?]⟩ : Node)]?
        g.index[(⟨.eq, [i, ← g.index[(⟨.add, [x, u]⟩ : Node)]?]⟩ : Node)]?
      if let some e := sum then facts := facts.push (.law i [(e, true)])
    | _ => pure ()
    -- What a choice between numbers is at least and at most.
    let known (t : Nat) : Dom := ranges.getD t .any
    match ranges[i]!, g.sorts[i]! with
    | .num I _, some .int =>
      if g.linears[i]! == .term i then
        for (k, upper) in [(I.lo, false), (I.hi, true)] do
          if let some k := k then a := a.addBound p g.sorts g.linears (.bound i k upper) none known
    | .real S, _ =>
      if g.quotients[i]! == .term i then
        for (l, upper) in [(S.lo, false), (S.hi, true)] do
          if let some l := l then a := a.addRealBound p g (.bound i l upper) none known
    | _, _ => pure ()
  -- Each term with a value of its own needs a variable.
  let (simplex, rows) := (a.simplex, a.rows)
  a := { a with simplex := {}, rows := {} }
  let grow (why : Array Nat) : Array Nat := why ++ Array.replicate (simplex.rowOf.size - why.size) 0
  s := { s with simplex, rows, whyLo := grow s.whyLo, whyHi := grow s.whyHi }.addDifferences
  -- Which literals the bounds depend on.
  let vars := b.gates.decls.size
  let mut uses := uses ++ Array.replicate (2 * vars - uses.size) #[]
  let mut guides := guides ++ Array.replicate (vars - guides.size) 0
  for k in [first:a.bounds.size] do
    let c := a.bounds[k]!
    match c.condition with
    | none => s := s.tighten c.var c.lower c.value (Cover.Cause.of .bound k) 0
    | some (i, v) =>
      if let some l := literalOf b i true then
        literals := literals.insert i l
        uses := uses.modify (if v then l else l ^^^ 1) (·.push k)
  -- Comparisons with the same sum imply each other.
  let mut steps := steps ++ Array.replicate (s.simplex.rowOf.size - steps.size) #[]
  let mut touched := #[]
  for (i, k) in comparisons do
    let (x, y) := (a.bounds[k]!, a.bounds[k + 1]!)
    let step : Step.Bound := if x.lower then
        { node := i, value := false, limit := y.value, upper := k + 1, lower := k }
      else { node := i, value := true, limit := x.value, upper := k, lower := k + 1 }
    if !steps[x.var]!.any (·.upper ≥ first) then touched := touched.push x.var
    steps := steps.modify x.var (·.push step)
    if let some l := literals[i]? then
      guides := guides.set! (l / 2) ((if l % 2 == 0 then k else k + 1) + 1)
  for v in touched do
    steps := steps.modify v (·.qsort isLess)
    facts := facts ++ chain a steps[v]! first
  return (facts, { isActive := true, graph := g, ranges, arithmetic := a, bounds := s, uses, literals, steps, guides
                   seen := 0, isOpen := true, lemmas })

/-- The nodes below a number that say which values it can have, from the leaves up. -/
private partial def below (n : Numbers) (i : Nat) (done : Std.HashSet Nat × Array Nat) :
    Std.HashSet Nat × Array Nat :=
  if done.1.contains i || !(n.graph.sorts[i]! matches some .int | some .real) then done
  else
    let done := (done.1.insert i, done.2)
    let (seen, all) := n.graph.nodes[i]!.args.foldl (init := done) fun done a => n.below a done
    (seen, all.push i)

/-- A fact from the search, with the reasons for the ranges that it uses. The search leaves them out,
because few of its facts matter in the end. -/
def explain (n : Numbers) : Fact → Fact
  | .cell parts reasons =>
    let ranged := reasons.flatMap fun
      | .linear weights => weights.filterMap fun
        | (_, .bound i ..) => some i
        | _ => none
      | .real weights => weights.filterMap fun
        | (_, .bound i ..) | (_, .integer (.bound i ..)) => some i
        | _ => none
      | _ => []
    let (_, all) := ranged.foldl (init := ({}, #[])) fun done i => n.below i done
    .cell parts (all.toList.map .node ++ reasons)
  | f => f

/-- The variables of the clauses that have a meaning here. -/
def variables (n : Numbers) (first : Nat := 0) : Array Nat :=
  (n.arithmetic.bounds.extract first).filterMap fun b =>
    b.condition.bind fun (i, _) => n.literals[i]?.map (· / 2)

/-- Those of them that are the condition of a choice between numbers. A comparison does not matter if no
clause is about it, but these do. -/
def conditions (n : Numbers) : Array Nat :=
  n.arithmetic.bounds.filterMap fun b => b.condition.bind fun (i, _) =>
    if n.graph.nodes[i]!.op matches .le | .realLe then
      match b.source with
      | .relation j _ | .integer (.relation j _) =>
        if i == j then none else n.literals[i]?.map (· / 2)
      | _ => none
    else n.literals[i]?.map (· / 2)

/-! ## During the search -/

/-- Go back to when the trail had this size. -/
def backtrack (n : Numbers) (size : Nat) : Numbers :=
  if !n.isActive then n
  else
    let { bounds, seen, .. } := n
    let n := { n with bounds := default }
    { n with bounds := bounds.backtrack size, seen := min seen size }

/-- How many pivots to try before the search looks at its limit. -/
def maxPivots : Nat := 1000

/-- The clause that says that these bounds contradict each other, which becomes a part of `lemmas`. -/
private def learn (n : Numbers) (used : Array Cover.Bounds.Used) : Clause × Numbers :=
  let reason := reasonOf n.arithmetic (used.map fun b => (b.weight, Cover.Cause.index b.why)).toList
  let parts := (used.filterMap fun b => n.arithmetic.bounds[Cover.Cause.index b.why]!.condition).qsort
    fun a b => a.1 < b.1
  let parts := parts.foldl (init := #[]) fun all p => if all.back? == some p then all else all.push p
  let clause := parts.map fun (i, v) => n.literalFor i !v
  let { lemmas, .. } := n
  let n := { n with lemmas := #[] }
  (clause, { n with lemmas := lemmas.push (clause, .cell parts.toList [reason]) })

/-- Rows with more variables than this are not used to find out what they imply. -/
def maxRow : Nat := 40

/-- How many comparisons a bound of their variable makes false, if it is a `lower` one, or else how many
it does not make true. These come first. -/
private partial def countBelow (steps : Array Step.Bound) (bound : Limit) (lower : Bool) (lo hi : Nat) :
    Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    let l := steps[mid]!.limit
    if l.value < bound.value ||
        l.value == bound.value && (if lower then l.strict || bound.strict else l.strict && !bound.strict) then
      countBelow steps bound lower (mid + 1) hi
    else countBelow steps bound lower lo mid
  else lo

/-- What the bounds of the variables of a row imply for the comparisons with one of them: literals that
have no value yet, each with a clause whose other literals are false. -/
private def impliedByRow (n : Numbers) (value : ByteArray) (occurs : Nat → Bool) (r : Nat)
    (found : Array (Nat × Clause)) : Array (Nat × Clause) × Numbers := Id.run do
  let s := n.bounds.simplex
  let row := s.rows[r]!
  let size := row.vars.size
  if size > maxRow then return (found, n)
  let mut n := n
  let mut found := found
  -- The sum of `coefficient * variable` over the row is `0`, with the basic variable at the end.
  let coefficient (k : Nat) : Int := if k < size then row.coeffs[k]! else -row.den
  let varAt (k : Nat) : Nat := if k < size then row.vars[k]! else row.basic
  for up in [true, false] do
    -- The greatest value of the sum of all but one term gives a lower bound of that term.
    let bound (k : Nat) : Option Limit :=
      if (0 < coefficient k) == up then s.hi[varAt k]! else s.lo[varAt k]!
    let mut sum : Rat := 0
    let mut stricts := 0
    let mut missing := none
    let mut isOpen := false
    for k in [0:size + 1] do
      match bound k with
      | some l =>
        sum := Rational.add sum (Rational.mul (coefficient k) l.value)
        if l.strict then stricts := stricts + 1
      | none =>
        if missing.isSome then
          isOpen := true
          break
        missing := some k
    if isOpen then continue
    for k in (match missing with | some k => [k:k + 1] | none => [0:size + 1]) do
      let v := varAt k
      if n.steps[v]!.isEmpty then continue
      let c := coefficient k
      -- What the others are at most, or at least if not `up`.
      let (rest, others) := match bound k with
        | some l => (Rational.add sum (-(Rational.mul c l.value)), stricts - (if l.strict then 1 else 0))
        | none => (sum, stricts)
      let strict := others != 0
      let lower := (0 < c) == up
      let x := Rational.mul (-rest) (Rational.ratio 1 c)
      let limit : Limit :=
        if s.isReal[v]! then { value := x, strict }
        else
          let l : Limit := { value := x, strict }
          { value := ((if lower then Span.least l else Span.greatest l : Int) : Rat) }
      let steps := n.steps[v]!
      -- The comparison that this decides: the highest one that is false, or the lowest that is true.
      let count := countBelow steps limit lower 0 steps.size
      if count == (if lower then 0 else steps.size) then continue
      let step := steps[if lower then count - 1 else count]!
      let l := n.literalFor step.node (if lower then !step.value else step.value)
      let known : UInt8 := value.get! l
      if known != 0 || !occurs (l / 2) then continue
      -- Its opposite and the other bounds contradict each other.
      let index := if lower then step.upper else step.lower
      let b := n.arithmetic.bounds[index]!
      let assumed : Cover.Bounds.Used :=
        { weight := c.natAbs, var := v, lower := !lower, value := b.value
          why := Cover.Cause.of .bound index, before := 0 }
      let others := (List.range (size + 1)).filterMap fun j =>
        if j == k then none else some ((coefficient j).natAbs, varAt j, (0 < coefficient j) != up)
      let used := n.bounds.weaken others [assumed]
      let (clause, n') := n.learn used
      n := n'
      found := found.push (l, clause)
  return (found, n)

/-- What the rows imply that have a variable with a new bound. -/
private def impliedByRows (n : Numbers) (value : ByteArray) (occurs : Nat → Bool)
    (changed : Array Nat) : Array (Nat × Clause) × Nat × Numbers := Id.run do
  let mut n := n
  let mut found := #[]
  let mut work := 0
  let mut rows : Std.HashSet Nat := {}
  for v in changed do
    let all : Array Nat := match n.bounds.simplex.rowOf[v]! with
      | some r => #[r]
      | none => n.bounds.simplex.cols[v]!
    for r in all do
      if work > 1000 then return (found, work, n)
      if rows.contains r then continue
      rows := rows.insert r
      work := work + min 10 n.bounds.simplex.rows[r]!.vars.size
      let (found', n') := n.impliedByRow value occurs r found
      found := found'
      n := n'
  return (found, work, n)

/-- What the values of variables say about numbers. -/
structure Findings where
  /-- A clause whose literals are all false. -/
  conflict : Option Clause := none
  /-- Literals that have no value, each with a clause whose other literals are false. -/
  implied : Array (Nat × Clause) := #[]
  /-- A measure for the time that it took. -/
  work : Nat

/-- The variables with bounds that are newer than this time. -/
private def changedSince (replaced : Array Cover.Replaced) (time : Nat) : Array Nat :=
  go replaced.size #[]
where
  go : Nat → Array Nat → Array Nat
    | 0, found => found
    | k + 1, found =>
      let b := replaced[k]!
      if b.time ≤ time then found else go k (found.push b.var)

/-- Look at what became true. All clauses that this gives are a part of `lemmas`. Only variables that
the search gives a value to are implied (`occurs`): the others are not in any clause. -/
def consult (n : Numbers) (trail : Array Nat) (value : ByteArray) (occurs : Nat → Bool) :
    Findings × Numbers := Id.run do
  let { bounds, seen, .. } := n
  let n := { n with bounds := default }
  let mut s := bounds
  let mut k := seen
  let mut isNew := n.isOpen
  while k < trail.size && s.clash.isNone do
    let here : Array Nat := n.uses[trail[k]!]!
    for c in here do
      let b := n.arithmetic.bounds[c]!
      s := s.tighten b.var b.lower b.value (Cover.Cause.of .bound c) (k + 1)
      isNew := true
    k := k + 1
  let count := k - seen
  if !isNew then return ({ work := count }, { n with bounds := s, seen := k })
  let before := s.simplex.work
  let (found, s') := s.contradiction maxPivots
  s := s'
  let work := count + 5 + 40 * (s.simplex.work - before)
  if found.isEmpty then
    let isOpen := !s.differences.enabled && !s.simplex.suspects.isEmpty
    let n := { n with bounds := s, seen := k, isOpen }
    if s.differences.enabled || isOpen then return ({ work }, n)
    let (implied, more, n) := n.impliedByRows value occurs (changedSince n.bounds.replaced seen)
    return ({ implied, work := work + 20 * more }, n)
  let used := s.weaken found
  let (clause, n) := { n with bounds := s, seen := k, isOpen := false }.learn used
  return ({ conflict := some clause, work := work + 10 * used.size }, n)

/-- For a comparison, whether it is true in the solution that the simplex has. -/
def phase (n : Numbers) (v : Nat) : Option Bool :=
  match n.guides.getD v 0 with
  | 0 => none
  | k + 1 =>
    let b := n.arithmetic.bounds[k]!
    let x := if n.bounds.differences.enabled then n.bounds.differences.valueAt b.var
      else n.bounds.simplex.value[b.var]!
    some <| if x == b.value.value then !b.value.strict else decide (b.value.value < x) == b.lower

/-! ## After the search -/

/-- Give each variable of the simplex a value for a model. -/
def settle (n : Numbers) : Numbers :=
  let { bounds, .. } := n
  let n := { n with bounds := default }
  let bounds := bounds.sync
  { n with bounds := { bounds with simplex := bounds.simplex.settle } }

/-- The value of a sum. A term that nothing is known about is `0`. -/
def valueOf (n : Numbers) (x : Linear) : Rat :=
  x.terms.foldl (init := x.const) fun sum (t, c) => match n.arithmetic.varOf[t]? with
    | some v => Rational.add sum (Rational.mul c (n.bounds.simplex.valueAt v))
    | none => sum

/-- The value of a term. -/
def value (n : Numbers) (i : Nat) : Option Val :=
  match n.graph.sorts.getD i none with
  | some .int =>
    let x := n.valueOf n.graph.linears[i]!
    if x.den == 1 then some (.int x.num) else none
  | some .real =>
    let x := n.graph.quotients[i]!
    some (.real (n.valueOf x.sum / x.den))
  | _ => none

/-- Give the comparisons that the search has not decided the values that they have in the solution. What
is known about other variables can depend on them. -/
def decideRest (n : Numbers) (value : ByteArray) : ByteArray :=
  n.literals.fold (init := value) fun value i l =>
    let known : UInt8 := value.get! l
    if known != 0 then value
    else
      let isTrue : Option Bool := match n.graph.nodes[i]! with
        | ⟨op, [a, b]⟩ => match op, n.value a, n.value b with
          | .le, some (.int x), some (.int y) => some (x ≤ y)
          | .realLe, some (.real x), some (.real y) => some (x ≤ y)
          | .eq, some x, some y => some (x == y)
          | _, _, _ => none
        | _ => none
      match isTrue with
      | some true => (value.set! l 1).set! (l ^^^ 1) 2
      | some false => (value.set! l 2).set! (l ^^^ 1) 1
      | none => value

/-- An integer whose value is none, and that value. Products are left out, because what their factors
are says what they are. -/
def fractional (n : Numbers) : Option (Nat × Rat) :=
  n.arithmetic.termOf.size.fold (init := none) fun v _ found =>
    match found, n.arithmetic.termOf[v] with
    | none, some t =>
      let x := n.bounds.simplex.valueAt v
      if x.den == 1 || n.bounds.simplex.isReal[v]! || n.graph.nodes[t]!.op matches .mul then none
      else some (t, x)
    | _, _ => found

end Numbers

end Eremos.Circuit
