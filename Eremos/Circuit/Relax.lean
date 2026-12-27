import Eremos.Circuit.Numbers
import Eremos.Circuit.Plan
import Eremos.Products

/-!
# Sums of products of inequalities

A model of the clauses says that some comparisons of polynomials hold. Facts about single products
(`Products.lean`) only say that it is wrong for some values, so they can go on forever if it is wrong for all.
This looks for a reason that is about all values: products of these comparisons that add up to a negative
number.

- **An inequality is multiplied** by a term whose sign is known, and an equation by any term.
- **Each monomial is a variable of a linear program.** If that has no solution, then the row of the simplex that
  shows it is the sum. This is the reformulation-linearization technique of Sherali and Adams.
- **Most products cannot matter.** A monomial that has the same sign wherever it occurs never cancels, so what
  mentions it is left out, and then the same is true of others. Thousands of products become a few dozen
  like this. For the same reason, a product is only made if one of its monomials is there already.

For example, let `a * x ≤ c` hold for some `x`, and let `u ≥ 0` with `a * u = 0` and `c * u < 0`. The products
`(c - a * x) * u ≥ 0` and `(a * u) * x = 0` add up to `c * u ≥ 0`. Problems about templates for invariants are
full of this, because of Farkas's lemma.

Nothing here is proven: the checker multiplies and adds again.
-/

namespace Eremos.Circuit

open Eremos.Cover Std.Sat

/-! ## Why the outputs are true -/

/-- The gates whose values are enough to make the outputs true: `2` if they need to have them, and `1` if
others could do instead. -/
def implicant (g : Gates) (values : ByteArray) (outputs : Array Clause) : ByteArray := Id.run do
  let mut marks : ByteArray := ⟨Array.replicate g.decls.size 0⟩
  for c in outputs do
    if h : c.size = 1 then marks := marks.set! (c[0] / 2) 2
  for j in [0:g.decls.size] do
    let k := g.decls.size - 1 - j
    let mark := marks.get! k
    if mark == 0 then continue
    let some (.gate l r) := g.decls[k]? | continue
    if values.get! k == 1 then
      for x in [l, r] do
        if marks.get! x.gate < mark then marks := marks.set! x.gate mark
    else
      let isFalse (x : AIG.Fanin) : Bool := (values.get! x.gate == 1) == x.invert
      let x := if !isFalse l then r else if !isFalse r || marks.get! l.gate != 0 then l
        else if marks.get! r.gate != 0 then r else l
      if marks.get! x.gate == 0 then marks := marks.set! x.gate 1
  return marks

/-! ## Rows -/

/-- An inequality `sum ≥ 0`, or an equation `sum = 0` if there is a source for `-sum ≥ 0` too. -/
private structure Comparison where
  sum : Polynomial
  source : RealSource
  opposite : Option RealSource := none
  conditions : List (Nat × Bool) := []
deriving Inhabited

namespace Comparison

private def isEquation (r : Comparison) : Bool := r.opposite.isSome

private def constant (r : Comparison) : Int := match r.sum with
  | ([], c) :: _ => c
  | _ => 0

private def monomials (r : Comparison) : Polynomial := r.sum.filter fun (m, _) => !m.isEmpty

private def join (xs ys : List (Nat × Bool)) : List (Nat × Bool) :=
  ys.foldl (fun all y => if all.contains y then all else y :: all) xs

/-- Multiply an equation by a term, or an inequality by what is known of its sign. -/
private def times (r : Comparison) (w : Nat) (sign : Option Comparison) : Option Comparison :=
  match r.opposite, sign with
  | some opposite, _ => some {
      r with sum := r.sum.mul (.term w), source := .cancel r.source opposite (.term w)
             opposite := some (.cancel opposite r.source (.term w)) }
  | none, some s => some {
      sum := r.sum.mul s.sum, source := .times r.source s.source, conditions := join r.conditions s.conditions }
  | none, none => none

end Comparison

/-- The most products to make, their degree, and the most rows for a linear program. -/
def maxMultiplied : Nat := 4000
def maxPower : Nat := 3
def maxRelaxed : Nat := 1000

/-- For each term with a known sign the row that says so: that `w` or `-w` is at least a number that is not
negative, and as small as possible. -/
private def signsOf (rows : Array Comparison) : Std.HashMap Nat Comparison :=
  rows.foldl (init := {}) fun signs r => match r.monomials, r.isEquation with
    | [([w], a)], false =>
      if a.natAbs == 1 && r.constant ≤ 0 && (signs[w]?).all fun s => s.constant < r.constant then
        signs.insert w r
      else signs
    | _, _ => signs

/-- The rows and all products of them that could matter, because they share a monomial with another one. -/
private def multiplied (rows : Array Comparison) : Array Comparison := Id.run do
  let signs := signsOf rows
  let mut about : Std.HashMap Monomial (Array Nat) := {}
  for i in [0:rows.size] do
    for (m, _) in rows[i]!.monomials do
      about := about.alter m fun all => some ((all.getD #[]).push i)
  let mut all := rows
  let mut done : Std.HashSet (Nat × Nat) := {}
  let mut seen : Std.HashSet Monomial := {}
  let mut waiting : Array Monomial := #[]
  for r in rows do
    for (m, _) in r.monomials do
      if m.length > 1 && !seen.contains m then
        seen := seen.insert m
        waiting := waiting.push m
  let mut k := 0
  while k < waiting.size && all.size < maxMultiplied do
    let m := waiting[k]!
    k := k + 1
    for w in m.eraseDups do
      for i in about.getD (m.erase w) #[] do
        if done.contains (i, w) then continue
        done := done.insert (i, w)
        let r := rows[i]!
        if r.sum.any fun (n, _) => n.length ≥ maxPower then continue
        let some new := r.times w signs[w]? | continue
        all := all.push new
        for (n, _) in new.sum do
          if n.length > 1 && !seen.contains n then
            seen := seen.insert n
            waiting := waiting.push n
  return all

/-- How often a monomial is in an equation, and with each sign in an inequality. -/
private structure Count where
  equations : Nat := 0
  positive : Nat := 0
  negative : Nat := 0
  rows : Array Nat := #[]
deriving Inhabited

/-- Whether no sum of the rows can be without this monomial if it uses one that has it. -/
private def Count.isStuck (c : Count) : Bool :=
  if c.equations == 0 then c.positive == 0 || c.negative == 0
  else c.equations == 1 && c.positive == 0 && c.negative == 0

/-- Leave out rows with a monomial that cannot cancel, until there are no more. The monomials are
numbers from here on. -/
private def pruned (rows : Array Comparison) : Array (Comparison × List (Nat × Int)) × Nat := Id.run do
  let mut index : Std.HashMap Monomial Nat := {}
  let mut counts : Array Count := #[]
  let mut numbered : Array (List (Nat × Int)) := #[]
  for i in [0:rows.size] do
    let r := rows[i]!
    let mut terms := []
    for (m, a) in r.monomials do
      let k := index.getD m counts.size
      if k == counts.size then
        index := index.insert m k
        counts := counts.push {}
      terms := (k, a) :: terms
      counts := counts.modify k fun c =>
        let c := { c with rows := c.rows.push i }
        if r.isEquation then { c with equations := c.equations + 1 }
        else if 0 < a then { c with positive := c.positive + 1 }
        else { c with negative := c.negative + 1 }
    numbered := numbered.push terms
  let mut isGone : ByteArray := ⟨Array.replicate rows.size 0⟩
  let mut waiting := (Array.range counts.size).filter (counts[·]!.isStuck)
  while !waiting.isEmpty do
    let k := waiting.back!
    waiting := waiting.pop
    for i in counts[k]!.rows do
      if isGone.get! i != 0 then continue
      isGone := isGone.set! i 1
      for (j, a) in numbered[i]! do
        let isEquation := rows[i]!.isEquation
        counts := counts.modify j fun c =>
          if isEquation then { c with equations := c.equations - 1 }
          else if 0 < a then { c with positive := c.positive - 1 }
          else { c with negative := c.negative - 1 }
        if counts[j]!.isStuck then waiting := waiting.push j
  let mut names : Std.HashMap Nat Nat := {}
  let mut left := #[]
  for i in [0:rows.size] do
    if isGone.get! i != 0 then continue
    let mut terms := []
    for (k, a) in numbered[i]! do
      let v := names.getD k names.size
      if v == names.size then names := names.insert k v
      terms := (v, a) :: terms
    left := left.push (rows[i]!, terms.mergeSort fun s t => s.1 ≤ t.1)
  return (left, names.size)

/-- The most pivots for one linear program. -/
def maxRelaxedPivots : Nat := 2000

/-- A sum of the rows that is a negative number: each with a weight, and whether to take the opposite of
it. Also how much work this was. -/
private def combination (rows : Array (Comparison × List (Nat × Int))) (variables : Nat) :
    List (Nat × Comparison × Bool) × Nat := Id.run do
  let mut s : Simplex := {}
  for _ in [0:variables] do s := (s.addVar true).2
  for (r, terms) in rows do
    let (v, s') := s.addRow terms
    let bound : Limit := { value := (-r.constant : Int) }
    s := s'.setBound v true bound
    if r.isEquation then s := s.setBound v false bound
  let (outcome, last) := s.solve maxRelaxedPivots
  let .infeasible i lower := outcome | return ([], last.work)
  let row := last.rows[i]!
  let mut found := [(row.den.natAbs, row.basic, lower)]
  for k in [0:row.vars.size] do
    let c := row.coeffs[k]!
    found := (c.natAbs, row.vars[k]!, (0 < c) != lower) :: found
  return (found.map fun (w, v, lower) => (w, rows[v - variables]!.1, !lower), last.work)

/-! ## Facts -/

/-- What the search for sums of products knows from before. -/
structure Relaxation where
  /-- What each bound in `Arithmetic.bounds` says about polynomials. -/
  signs : Array (Option Polynomial) := #[]
  /-- The sets of comparisons that were looked at. -/
  seen : Std.HashSet UInt64 := {}
  /-- How many products and pivots there were. -/
  work : Nat := 0
  /-- For how many models to leave out the steps with values, which are longer after each failure. -/
  pause : Nat := 0
  /-- How many of these are left. -/
  left : Nat := 0
deriving Inhabited

/-- The longest pause after failures. -/
def maxPause : Nat := 63

/-- The most facts to look for at one time. -/
def maxRelaxedFacts : Nat := 8

/-- What a source says about polynomials, if these comparisons have these values. -/
private def signIn (n : Numbers) (conditions : List (Nat × Bool)) (source : RealSource) : Option Polynomial :=
  let g := n.graph
  let get (t : Nat) : Dom := match conditions.lookup t with
    | some v => .bool v
    | none => .any
  let fraction (a : Nat) : Fraction := { sum := g.polynomials.getD a (.term a) }
  let p : Problem := { nodes := g.nodes, asserts := #[] }
  (signOf g.sorts fraction (realInequality p g.sorts g.linears g.quotients get) source).bind fun s =>
    if s.strict then none else some s.sum

/-- Put numbers for some terms. -/
private def fix (values : Std.HashMap Nat Int) (x : Polynomial) : Polynomial :=
  x.foldl (init := []) fun sum (m, a) =>
    let (rest, a) := m.foldr (init := ([], a)) fun t (rest, a) => match values[t]? with
      | some v => (rest, a * v)
      | none => (t :: rest, a)
    if a == 0 then sum else Polynomial.add [(rest, a)] sum

/-- The rows for what holds, with one for both sides of an equation. -/
private def collect (all : Array (Polynomial × RealSource × List (Nat × Bool))) : Array Comparison := Id.run do
  let mut index : Std.HashMap Polynomial Nat := {}
  let mut rows : Array Comparison := #[]
  for (sum, source, conditions) in all do
    if index.contains sum then continue
    match index[sum.times (-1)]? with
    | some i =>
      if !rows[i]!.isEquation then
        rows := rows.modify i fun r => { r with
          opposite := some source, conditions := Comparison.join r.conditions conditions }
      index := index.insert sum i
    | none =>
      index := index.insert sum rows.size
      rows := rows.push { sum, source, conditions }
  return rows

/-- Add what the values of terms say to a sum of products that is only negative with these values, so that it is
negative without them. This takes comparisons of these terms with their values. If the other factors have a
known sign, one of the two is enough. -/
private def complete (n : Numbers) (s : Planner) (values : Std.HashMap Nat Int)
    (signs : Std.HashMap Nat Comparison) (sum : List (Nat × Comparison × Bool)) : Fact × Planner := Id.run do
  let mut s := s
  let mut parts := sum.foldl (init := []) fun all (_, r, _) => Comparison.join all r.conditions
  let mut weights := sum.map fun (w, r, isOpposite) =>
    (w, if isOpposite then r.opposite.getD r.source else r.source)
  let mut left : Polynomial := []
  if !values.isEmpty then
    let conditions := parts
    for (w, source) in weights do
      left := left.add (((signIn n conditions source).getD []).times w)
  while true do
    let some (m, a) := left.find? fun (m, _) => m.any values.contains | break
    let some t := m.find? values.contains | break
    let v := values.getD t 0
    let (k, s₁) := s.add ⟨.int v, []⟩ .int
    let (e, s₂) := s₁.add ⟨.le, [t, k]⟩ .bool
    let (f, s₃) := s₂.add ⟨.le, [k, t]⟩ .bool
    s := { s₃ with waiting := (s₃.waiting.push e).push f }
    let (below, above) := (RealSource.integer (.relation e true), RealSource.integer (.relation f true))
    let rest := m.erase t
    -- The rest is not negative, or not positive, and there are comparisons that say so.
    let sign : Option (Bool × List Comparison) := rest.foldl (init := some (false, [])) fun known w => do
      let (isNegative, all) ← known
      let r ← signs[w]?
      if r.constant != 0 then none
      return (isNegative != r.sum.any (·.2 < 0), r :: all)
    let source ← match sign with
      | some (isNegative, all) =>
        let isBelow := decide (0 < a) != isNegative
        parts := Comparison.join parts [(if isBelow then e else f, true)]
        parts := all.foldl (fun parts r => Comparison.join parts r.conditions) parts
        pure (all.foldl (fun x r => .times x r.source) (if isBelow then below else above))
      | none =>
        parts := Comparison.join parts [(e, true), (f, true)]
        -- `(v - t) * rest = 0`, as two inequalities.
        let (x, y) := rest.foldl (init := (below, above)) fun (x, y) w =>
          (.cancel x y (.term w), .cancel y x (.term w))
        pure (if 0 < a then x else y)
    weights := (a.natAbs, source) :: weights
    left := left.add ([(m, -a)] : Polynomial)
    if a * v != 0 then left := left.add [(rest, a * v)]
  return (.cell parts [.product weights], s)

/-- Look for sums of products of these rows. The next one has to be about other comparisons, if `mark` is not `2`
for these. -/
private def search (x : Relaxation) (rows : Array Comparison) (mark : Nat → Bool → UInt8) (most : Nat) :
    List (List (Nat × Comparison × Bool)) × Relaxation := Id.run do
  let mut x := x
  let mut rows := rows
  let mut found : List (List (Nat × Comparison × Bool)) := []
  while found.length < most do
    if let some r := rows.find? fun r => r.monomials.isEmpty && (r.constant < 0 || r.isEquation && r.constant != 0) then
      found := [(1, r, decide (0 < r.constant))] :: found
      return (found, x)
    let all := multiplied rows
    let (left, variables) := pruned all
    x := { x with work := x.work + all.size }
    if left.isEmpty || left.size > maxRelaxed then break
    let (sum, work) := combination left variables
    x := { x with work := x.work + work }
    if sum.isEmpty then break
    found := sum :: found
    let chosen := (sum.foldl (init := []) fun all (_, r, _) => Comparison.join all r.conditions).filter
      fun (c, v) => mark c v != 2
    if chosen.isEmpty then break
    rows := rows.filter fun r => !r.conditions.any chosen.contains
  return (found, x)

/-- Sums of products that show that the comparisons cannot all hold for which `mark` is not `0`. It is `2` if
they have to hold. If there are none, use the values of terms that have few of them (`isSmall`), and then all
comparisons that hold (`holds`) and are bounds of a term. Also says whether the facts are about all values. -/
def Relaxation.facts (x : Relaxation) (n : Numbers) (s : Planner) (mark : Nat → Bool → UInt8)
    (holds : Nat → Bool → Bool) (isSmall : Nat → Bool) : Array Fact × Bool × Planner × Relaxation := Id.run do
  let bounds := n.arithmetic.bounds
  let mut x := x
  for k in [x.signs.size:bounds.size] do
    let b := bounds[k]!
    let sum := signIn n b.condition.toList b.source
    x := { x with signs := x.signs.push sum }
  let mut hash : UInt64 := 7
  let mut base := #[]
  for k in [0:bounds.size] do
    let b := bounds[k]!
    let some sum := x.signs[k]! | continue
    if !(b.condition.all fun (c, v) => mark c v != 0) then continue
    hash := mixHash hash (hashOf k)
    base := base.push (sum, b.source, b.condition.toList)
  let mut s := s
  if !x.seen.contains hash then
    x := { x with seen := x.seen.insert hash }
    let (found, x') := search x (collect base) mark maxRelaxedFacts
    x := x'
    if !found.isEmpty then
      let mut facts := #[]
      for sum in found do
        let (fact, s') := complete n s {} {} sum
        s := s'
        facts := facts.push fact
      return (facts, true, s, x)
  if x.left > 0 then return (#[], false, s, { x with left := x.left - 1 })
  -- The values of terms in products that have few of them.
  let mut values : Std.HashMap Nat Int := {}
  let mut factors : Std.HashSet Nat := {}
  for (sum, _, _) in base do
    for (m, _) in sum do
      if m.length > 1 then for t in m do factors := factors.insert t
  for t in factors do
    if isSmall t then
      let v := n.valueOf n.graph.linears[t]!
      if v.den == 1 then values := values.insert t v.num
  for useAll in [false, true] do
    if !useAll && values.isEmpty then continue
    let mut all := base
    if useAll then
      -- The closest bounds of each factor.
      let mut closest : Std.HashMap (Nat × Bool) (Int × Nat) := {}
      for k in [0:bounds.size] do
        let some sum := x.signs[k]! | continue
        let b := bounds[k]!
        if !(b.condition.all fun (c, v) => holds c v) then continue
        let (t, a, c) ← match sum with
          | [([], c), ([t], a)] => pure (t, a, c)
          | [([t], a)] => pure (t, a, 0)
          | _ => continue
        if a.natAbs != 1 || !factors.contains t || values.contains t then continue
        -- What the model does not satisfy is not in use.
        if (a : Rat) * n.valueOf n.graph.linears[t]! + c < 0 then continue
        let key := (t, decide (0 < a))
        if (closest[key]?).all fun (d, _) => c < d then closest := closest.insert key (c, k)
      for (_, _, k) in closest do
        let b := bounds[k]!
        if let some sum := x.signs[k]! then all := all.push (sum, b.source, b.condition.toList)
    -- An equation has to be one without the values too.
    let fixed := (collect all).map fun r => { r with sum := fix values r.sum }
    hash := 11
    for r in fixed do hash := mixHash hash (Hashable.hash r.sum)
    if x.seen.contains hash then continue
    x := { x with seen := x.seen.insert hash }
    let (found, x') := search x fixed mark 1
    x := x'
    if let sum :: _ := found then
      let (fact, s') := complete n s values (signsOf (collect all)) sum
      return (#[fact], false, s', { x with pause := 0 })
  let pause := min (2 * x.pause + 1) maxPause
  return (#[], false, s, { x with pause, left := pause })
where
  hashOf (k : Nat) : UInt64 := hash k

end Eremos.Circuit
