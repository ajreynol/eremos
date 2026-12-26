import Eremos.Cover.Near
import Eremos.Roots

/-!
# Certificates for models with roots

The search with covers finds points at which the equations of a cell only nearly hold, because their
solutions are not rational (`Eremos/Cover/Near.lean`). This makes a certificate from such a point, which
`Eremos/Roots.lean` can check.
-/

namespace Eremos.Roots

open Cover (Near.Point)

/-- The nodes of an extended problem. -/
structure Builder where
  nodes : Array Node
  index : Std.HashMap Node Nat

abbrev BuildM := StateM Builder

def add (op : Op) (args : List Nat := []) : BuildM Nat := modifyGet fun b =>
  match b.index[(⟨op, args⟩ : Node)]? with
  | some i => (i, b)
  | none => (b.nodes.size, {
      nodes := b.nodes.push ⟨op, args⟩, index := b.index.insert ⟨op, args⟩ b.nodes.size })

/-- A polynomial over some terms. -/
def polynomial (terms : Array Nat) (x : Polynomial) : BuildM Nat := do
  let mut sum : Option Nat := none
  for (m, a) in x do
    let mut product ← if a == 1 && !m.isEmpty then pure none else some <$> add (.real a)
    for v in m do
      product ← some <$> match product with
        | none => pure terms[v]!
        | some i => add .realMul [i, terms[v]!]
    if let some i := product then
      sum ← some <$> match sum with
        | none => pure i
        | some s => add .realAdd [s, i]
  match sum with
  | some s => return s
  | none => add (.real 0)

/-- The most monomials when an equation of the problem is written as a polynomial. -/
def maxMonomials : Nat := 400

/-- Every real term as a polynomial over terms that are not sums or products, unless it is too large. -/
def expansions (p : Problem) : Array (Option Fraction) := p.nodes.foldl (init := #[]) fun result n =>
  let of (a : Nat) : Option Fraction := result.getD a none
  result.push <| match n with
    | ⟨.real q, []⟩ => some (.const q)
    | ⟨.realAdd, [a, b]⟩ => do
      let (x, y) := (← of a, ← of b)
      guard (x.sum.length + y.sum.length ≤ maxMonomials)
      return x.add y
    | ⟨.realMul, [a, b]⟩ => do
      let (x, y) := (← of a, ← of b)
      guard (x.sum.length * y.sum.length ≤ maxMonomials)
      return x.mul y
    | _ => some (.term result.size)

/-- The equations of a problem: for each polynomial the two sides, and whether their difference is a
negative multiple of it. An inequality can be half of an equation. -/
def equations (p : Problem) : Std.HashMap Polynomial (Nat × Nat × Bool) :=
  let sorts := p.sorts
  let expansions := expansions p
  p.nodes.foldl (init := {}) fun result n =>
    match n with
    | ⟨.eq, [a, b]⟩ | ⟨.realLe, [a, b]⟩ =>
      if sorts[a]! != some .real then result
      else match expansions[a]!, expansions[b]! with
        | some x, some y =>
          let x := (x.add { y with sum := y.sum.times (-1) }).sum
          let isNegative := (x.mergeSort fun a b => decide (a.1 ≤ b.1)).head?.any (·.2 < 0)
          result.insertIfNew (Cover.Near.normal x) (a, b, isNegative)
        | _, _ => result
    | _ => result

/-- The step for a root. If its polynomial is from an equation of the problem, then the term is too, which
makes the claims easier. -/
def step (p : Problem) (equations : Std.HashMap Polynomial (Nat × Nat × Bool)) (terms : Array Nat)
    (name : String) (r : Cover.Near.Root) : BuildM RootStep := do
  let var := terms[r.var]!
  let known := equations[Cover.Near.normal (r.poly.map fun (m, a) => ((m.map (terms[·]!)).mergeSort, a))]?
  let (poly, rises) ← match known with
    | none => pure (← polynomial terms r.poly, r.rises)
    | some (a, b, isNegative) =>
      let poly ← match p.nodes[b]!.op with
        | .real 0 => pure a
        | .real q => add .realAdd [a, ← add (.real (-q))]
        | _ => add .realAdd [a, ← add .realMul [← add (.real (-1)), b]]
      pure (poly, r.rises != isNegative)
  let origin ← add (.real 0)
  let low ← add (.real r.lower)
  let high ← add (.real r.upper)
  let most ← add .realLe [poly, origin]
  let least ← add .realLe [origin, poly]
  return {
    name, var, poly, lower := r.lower, upper := r.upper, rises, zero := origin, low, high
    atLow := ← add .eq [var, low], atHigh := ← add .eq [var, high]
    above := ← add .realLe [low, var], below := ← add .realLe [var, high]
    most, least, notMost := ← add .not [most], notLeast := ← add .not [least] }

/-- A certificate and a model for a point. All variables of its equations have to be constants. -/
def certificate (p : Problem) (terms : Array Nat) (point : Near.Point) (m : Model) :
    Option (Certificate × Model) := do
  let name (t : Nat) : Option String := match p.nodes[t]? with
    | some ⟨.const x .real, []⟩ => some x
    | _ => none
  -- An equation that only says what another term is needs no root.
  let isUsed (v : Nat) : Bool := point.roots.any fun r => r.var != v && r.poly.any (·.1.contains v)
  let roots := point.roots.filter fun r => (name terms[r.var]!).isSome || isUsed r.var
  let mut m := m
  for v in [0:terms.size] do
    if let some x := name terms[v]! then m := m.set x (.real point.value[v]!)
  let named ← roots.mapM fun r => do
    guard ((Cover.Near.variables r.poly).all fun v => (name terms[v]!).isSome)
    return (← name terms[r.var]!, r)
  let equations := equations p
  let build : BuildM Certificate := do
    let mut known := []
    for i in [0:p.nodes.size] do
      if let ⟨.const x s, []⟩ := p.nodes[i]! then
        if s == .real && named.any (·.1 == x) then continue
        match m.get x s with
        | some (.bool true) => known := i :: known
        | some (.bool false) => known := (← add .not [i]) :: known
        | some (.int k) => known := (← add .eq [i, ← add (.int k)]) :: known
        | some (.real q) => known := (← add .eq [i, ← add (.real q)]) :: known
        | some (.word w x) => known := (← add .eq [i, ← add (.word w x.toNat)]) :: known
        | _ => pure ()
    let steps ← named.mapM fun (x, r) => step p equations terms x r
    let mut all := p.asserts.back!
    for a in p.asserts.pop.reverse do all ← add .and [a, all]
    let wrong ← add .not [all]
    return { nodes := (← get).nodes.extract p.nodes.size, known, steps, all, wrong }
  let (c, _) := build.run {
    nodes := p.nodes, index := p.nodes.size.fold (init := {}) fun i h index => index.insertIfNew p.nodes[i] i }
  return (c, { m with roots := named.map fun (x, r) => {
    name := x, lower := r.lower, upper := r.upper
    polynomial := r.poly.map fun (n, a) => (n.filterMap fun v => name terms[v]!, a) } })

end Eremos.Roots
