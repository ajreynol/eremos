import Eremos.Circuit.Numbers

/-!
# Products of integers

The simplex has a variable for the product of two terms, and gives it any value at first. Where that is
wrong, the search gets a fact that says so. For a product `u * w`, let `v` be the value of `u`. If
`u ≤ v` and `w ≥ 0`, then `(v - u) * w` is not negative, so `u * w ≤ v * w`. The other signs give three
more facts like this. Their conclusions are linear, and if `u` has one of a few values, then the facts
about these say everything about the product.

So one factor of each product is chosen for its values, and the other one stays a term.

If neither has only a few values, this could go on forever, for example with `a ≤ b`, `c ≥ 0` and
`a * c > b * c`. So an inequality that holds is multiplied by a factor with a known sign as well, which
says something about all values: `a * c ≤ b * c`.

Nothing here is proven, because the checker derives the facts again.
-/

namespace Eremos.Circuit

open Eremos.Cover

namespace Planner

private def number (s : Planner) (k : Int) : Nat × Planner := s.add ⟨.int k, []⟩ .int

/-- The comparison `x ≤ y` if `upper`, and `y ≤ x` if not. -/
private def compare (s : Planner) (x y : Nat) (upper : Bool) : Nat × Planner :=
  let (e, s) := s.add ⟨.le, if upper then [x, y] else [y, x]⟩ .bool
  (e, { s with waiting := s.waiting.push e })

/-- The term `k * x`. -/
private def multiple (s : Planner) (k : Int) (x : Nat) : Nat × Planner :=
  if k == 0 then s.number 0
  else if k == 1 then (x, s)
  else
    let (c, s) := s.number k
    s.add ⟨.mul, [c, x]⟩ .int

end Planner

/-- The most facts about products to add at one time. -/
def maxProducts : Nat := 300

/-- A product that the solution gets wrong. -/
private structure Wrong where
  node : Nat
  /-- The factor that is chosen for its value, whether it is the first one, and the value. -/
  factor : Nat
  isFirst : Bool
  value : Int
  /-- The other factor, and its value. -/
  other : Nat
  otherValue : Int
  /-- Whether the product is too large. -/
  isLarge : Bool

/-- The values that a term can have in any model, as far as is known. The search is at level `0`, so
this includes all bounds that it knows by then. -/
private def Numbers.rangeOf (n : Numbers) (t : Nat) : Itv :=
  let start : Itv := match n.ranges[t]? with
    | some (.num I _) => I
    | _ => {}
  match n.arithmetic.varOf[t]? with
  | none => start
  | some v =>
    let s := n.bounds.simplex
    start.inter ⟨s.lo[v]!.map (·.value.ceil), s.hi[v]!.map (·.value.floor)⟩

/-- How many values a term can have after the first, if these are known to be few. -/
private def sizeOf (n : Numbers) (t : Nat) : Option Nat :=
  match n.rangeOf t with
  | ⟨some lo, some hi⟩ => if hi - lo < 16 then some (hi - lo).toNat else none
  | _ => none

/-- Whether it is known that a term has few values. -/
def hasFewValues (n : Numbers) (t : Nat) : Bool := (sizeOf n t).isSome

/-- The products that the solution gets wrong, those that are most wrong first. -/
private def wrongProducts (n : Numbers) (products : Array Nat) : Array Wrong := Id.run do
  let value (t : Nat) : Rat := n.valueOf n.graph.linears[t]!
  let products := products.filter fun i => n.graph.linears[i]! == .term i
  let mut uses : Std.HashMap Nat Nat := {}
  for i in products do
    for t in n.graph.nodes[i]!.args do uses := uses.insert t (uses.getD t 0 + 1)
  let mut found := #[]
  for i in products do
    let ⟨_, [a, b]⟩ := n.graph.nodes[i]! | continue
    let (x, y, z) := (value a, value b, value i)
    -- If a factor is a product too, and has a fraction as its value, then that one is wrong as well.
    if x.den != 1 || y.den != 1 then continue
    let (x, y) := (x.num, y.num)
    if z == (x * y : Int) then continue
    -- The factor with few values. Or else the one that is closer to `0` now, because the facts about
    -- one value of it say everything about all values of the other one.
    let isFirst : Bool := match sizeOf n a, sizeOf n b with
      | some k, some l => k ≤ l
      | some _, none => true
      | none, some _ => false
      | none, none => x.natAbs < y.natAbs || x.natAbs == y.natAbs && uses.getD b 0 ≤ uses.getD a 0
    let (u, v, w, m) := if isFirst then (a, x, b, y) else (b, y, a, x)
    found := found.push { node := i, factor := u, isFirst, value := v, other := w, otherValue := m
                          isLarge := ((x * y : Int) : Rat) < z }
  return found

/-- The value of a term that is closest to `0`, as far as is known. -/
private def centerOf (n : Numbers) (t : Nat) : Int :=
  match n.rangeOf t with
  | ⟨some lo, some hi⟩ => max lo (min hi 0)
  | ⟨some lo, none⟩ => max lo 0
  | ⟨none, some hi⟩ => min hi 0
  | ⟨none, none⟩ => 0

/-- How far from the center the search looks for the value of each term. -/
abbrev Reach := Std.HashMap Nat Nat

/-- Comparisons that keep a term close to `0`, or else the search could go on with larger and larger
values. It decides them to be true before anything else. If they are false in every model, the next ones
allow twice as much. -/
def Planner.keepClose (s : Planner) (n : Numbers) (reach : Reach) (t : Nat) (value : Int) :
    List Nat × Reach × Planner :=
  let center := centerOf n t
  let far := (value - center).natAbs
  let old := reach.getD t 0
  if old != 0 && far ≤ old then ([], reach, s)
  else
    let size : Nat := if old == 0 then 1 else 2 ^ (far.log2 + 1) - 1
    let (k, s) := s.number (center + size)
    let (e, s) := s.compare t k true
    let (l, s) := s.number (center - size)
    let (f, s) := s.compare t l false
    ([e, f], reach.insert t size, s)

/-- A fact about a product. If the other factor has the sign that it has now, and the chosen one is on the
right side of its value, then the product is at most the one with that value if `isLarge`, and at least
that if not. -/
private def productFact (s : Planner) (x : Wrong) : Fact × Planner :=
  let isNegative := x.otherValue < 0
  let upper := x.isLarge != isNegative
  let (k, s) := s.number x.value
  let (nought, s) := s.number 0
  let (first, s) := s.compare x.factor k upper
  let (second, s) := s.compare x.other nought isNegative
  let (product, s) := s.multiple x.value x.other
  let (result, s) := s.compare x.node product x.isLarge
  let source := if x.isFirst then .corner x.node x.value 0 upper isNegative
    else .corner x.node 0 x.value isNegative upper
  (.cell [(first, true), (second, true), (result, false)]
    [.node k, .node nought, .node first, .node second,
      .linear [(1, source), (1, .relation result true)]], s)

/-- An inequality with more terms than this is not multiplied. -/
def maxSummands : Nat := 5

/-- For each of the terms, the inequalities about it, as indices into `Arithmetic.bounds`. -/
private def inequalitiesOf (n : Numbers) (terms : Std.HashSet Nat) : Std.HashMap Nat (Array Nat) := Id.run do
  let mut all := {}
  for h : k in [0:n.arithmetic.bounds.size] do
    let b := n.arithmetic.bounds[k]
    if b.source matches .integer (.relation ..) && b.condition.isSome &&
        b.expression.terms.length ≤ maxSummands then
      for (t, _) in b.expression.terms do
        if terms.contains t then all := all.insert t ((all.getD t #[]).push k)
  return all

/-- If an inequality `e ≥ 0` holds and `w` has the sign that it has now, then `e * w` has this sign too. This
is a fact about products. One of these may be new, if it has two factors. -/
private def multiply (n : Numbers) (s : Planner) (holds : Nat → Bool → Bool) (k w : Nat) :
    Option Fact × Planner := Id.run do
  let b := n.arithmetic.bounds[k]!
  let (.integer source, some (c, v)) := (b.source, b.condition) | return (none, s)
  if !holds c v then return (none, s)
  let g := n.graph
  let some e := simpleInequality { nodes := g.nodes, asserts := #[] } g.sorts g.linears
    (fun i => if i == c then .bool v else .any) source | return (none, s)
  let value (t : Nat) : Rat := n.valueOf g.linears[t]!
  let factorsOf (t : Nat) : Monomial := s.factors.getD t [t]
  let mut total : Rat := value w * e.const
  let mut known : List (Option Nat × Nat × Int) := []
  let mut hasNew := false
  for (t, a) in e.terms do
    let m := (factorsOf t ++ factorsOf w).mergeSort
    match s.monomials[m]? with
    | some i =>
      -- The same product may have been made of other factors.
      let args := if i < g.nodes.size then g.nodes[i]!.args.map (g.linears[·]!) else []
      if args != [.term t, .term w] && args != [.term w, .term t] then return (none, s)
      total := total + a * value i
      known := (some i, t, a) :: known
    | none =>
      if hasNew || m.length > 2 then return (none, s)
      hasNew := true
      total := total + a * (value t * value w)
      known := (none, t, a) :: known
  if total == 0 then return (none, s)
  let isNegative := 0 < total
  if if isNegative then 0 < value w else value w < 0 then return (none, s)
  let mut s := s
  let mut sum : Linear := (Linear.term w).scale e.const
  let mut nodes := []
  for (i, t, a) in known do
    let i ← match i with
      | some i => pure i
      | none =>
        let (i, s') := s.addMonomial [min t w, max t w]
        s := s'
        pure i
    nodes := i :: nodes
    sum := sum.add ((Linear.term i).scale a)
  let (nought, s₁) := s.number 0
  let (sign, s₂) := s₁.compare w nought isNegative
  let (t, s₃) := s₂.addLinear (sum.tighten)
  let (result, s₄) := s₃.compare t nought isNegative
  return (some (.cell [(c, v), (sign, true), (result, false)].eraseDups
    [.linear [(1, .times source (.relation sign true) nodes), (1, .relation result true)]]), s₄)

/-- Facts about the products that the solution gets wrong, and comparisons to decide first, which keep
the chosen factors close to `0`. -/
def productFacts (n : Numbers) (s : Planner) (known : Std.HashSet Fact) (reach : Reach)
    (holds : Nat → Bool → Bool) :
    Array Fact × Array Nat × Reach × Planner := Id.run do
  let mut s := s
  let mut facts := #[]
  let mut leads := #[]
  let mut reach := reach
  let wrong := wrongProducts n s.products
  -- If a factor has few values, then the facts about these are enough.
  let isWide (x : Wrong) : Bool := (sizeOf n x.factor).isNone
  let about := inequalitiesOf n (wrong.foldl (init := {}) fun all x =>
    if isWide x then (all.insert x.factor).insert x.other else all)
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for x in wrong do
    for (u, w) in if isWide x then [(x.factor, x.other), (x.other, x.factor)] else [] do
      let ⟨0, [(u, 1)]⟩ := n.graph.linears[u]! | continue
      let ⟨0, [(w, 1)]⟩ := n.graph.linears[w]! | continue
      for k in about.getD u #[] do
        if facts.size ≥ maxProducts || seen.contains (k, w) then continue
        seen := seen.insert (k, w)
        let (fact, s') := multiply n s holds k w
        s := s'
        if let some fact := fact then
          if !known.contains fact then facts := facts.push fact
    let (new, reach', s') := s.keepClose n reach x.factor x.value
    leads := leads ++ new
    reach := reach'
    s := s'
    if facts.size ≥ maxProducts then break
    -- What the solution violates now, and what it could violate next.
    for isLarge in [x.isLarge, !x.isLarge] do
      let (fact, s') := productFact s { x with isLarge }
      -- Even if the fact is known: with a reference to the old planner, Lean would copy it.
      s := s'
      if !known.contains fact then facts := facts.push fact
  return (facts, leads, reach, s)

end Eremos.Circuit
