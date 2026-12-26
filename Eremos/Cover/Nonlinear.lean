import Eremos.Cover.Arithmetic
import Eremos.Cover.Near

/-!
# Products of real numbers in a cell

The simplex has a variable for each product of terms, and at first its solution can give that any
value. Where that is wrong, there are inequalities about products that the solution violates:

* The domains of two factors have ends, and a product of what two ends say is not negative.
* A square is not negative, such as that of `x - c`, where `c` is the value of `x`.
* A term with one value can be multiplied by anything.
* Two inequalities that hold in the cell can be multiplied.

If these are not enough, then the search splits the domain of a factor at its value. The solution
itself may only be a little wrong. To find a model, `dive` gives factors values one after the other
until everything else is linear.

Nothing here is proven: the checker multiplies the polynomials again.
-/

namespace Eremos.Cover

/-- One end of the domain of a term, with what it says and the fact that it needs. -/
structure End where
  source : RealSource
  fact : Nat × Dom
  limit : Limit

def endOf (doms : Array Dom) (t : Nat) (upper : Bool) : Option End :=
  match doms.getD t .any with
  | .real S => (if upper then S.hi else S.lo).map fun l => {
      source := .bound t l upper, limit := l
      fact := (t, .real (if upper then ⟨none, some l⟩ else ⟨some l, none⟩)) }
  | .num I _ => (if upper then I.hi else I.lo).map fun k => {
      source := .integer (.bound t k upper), limit := { value := k }
      fact := (t, .num (if upper then .atMost k else .atLeast k)) }
  | _ => none

namespace Bounds

/-- The most inequalities about products to add at one time. -/
def maxPowerCuts : Nat := 40

/-- The most inequalities to multiply by each other. -/
def maxSigns : Nat := 24

/-- How many bits the numbers in squares may have, those to try first at the front. -/
def squareBits : List Nat := [4, 10, 16]

/-- Whether nothing depends on the value of a product in the simplex. -/
def isSpare (s : Bounds) (a : Arithmetic) (i : Nat) : Bool :=
  a.spare.contains i &&
    let v := a.varOf.getD i 0
    s.simplex.rowOf[v]!.isNone && s.simplex.uses v == 0

/-- What is wrong about products in the solution of the simplex: the product, its factors, and how
much too large it is, those that are most wrong first. -/
def wrongPowers (s : Bounds) (a : Arithmetic) : Array (Nat × Nat × Nat × Rat) :=
  let value (t : Nat) : Rat := s.simplex.valueAt (a.varOf.getD t 0)
  let spare := a.spare.fold (init := ({} : Std.HashSet Nat)) fun all i =>
    if s.isSpare a i then all.insert i else all
  let wrong := a.factorings.filterMap fun (m, u, w) =>
    if !spare.isEmpty && (spare.contains m || spare.contains u || spare.contains w) then none else
    let (z, xy) := (value m, value u * value w)
    if z == xy then none else some ((m, u, w, z - xy), (z - xy).abs / (1 + z.abs + xy.abs))
  -- Many of these can be equal, for which `Array.qsort` takes quadratic time.
  (wrong.toList.mergeSort fun x y => x.2 ≥ y.2).toArray.map (·.1)

/-- Add inequalities about products that the solution of the simplex violates. Returns whether there
were any. -/
def cutPowers (s : Bounds) (a : Arithmetic) (g : Graph) (doms : Array Dom) (time : Nat) :
    Bool × Bounds := Id.run do
  let before := s
  let wrong := before.wrongPowers a
  if wrong.isEmpty then return (false, s)
  let p : Problem := { nodes := g.nodes, asserts := #[] }
  let value (t : Nat) : Rat := before.simplex.valueAt (a.varOf.getD t 0)
  let sign := signOf g.sorts g.fraction
    (realInequality p g.sorts g.linears g.quotients (doms.getD · .any))
  let add (s : Bounds) (source : RealSource) (facts : List (Nat × Dom)) : Bool × Bounds :=
    match (sign source).bind fun x => (g.linearOf x.sum).map ((·, x.strict)) with
    | some (e, strict) => s.addCut a before source facts e time (strict := strict)
    | none => (false, s)
  let mut s := s
  let mut count := 0
  for (m, u, w, d) in wrong do
    if count ≥ maxPowerCuts then break
    let mut sources : List (RealSource × List (Nat × Dom)) := []
    -- A factor with one value.
    for (u, w) in [(u, w), (w, u)] do
      if let (some l, some h) := (endOf doms u false, endOf doms u true) then
        if l.limit.value == h.limit.value then
          let (y, z) := if d < 0 then (l, h) else (h, l)
          sources := [(.cancel y.source z.source (.term w), [l.fact, h.fact])]
    if sources.isEmpty then
      -- The ends whose product is violated most.
      let (x, y, z) := (value u, value w, value m)
      let mut best : Option (Rat × RealSource × List (Nat × Dom)) := none
      for upper in [true, false] do
        for upper' in [true, false] do
          let (some k, some l) := (endOf doms u upper, endOf doms w upper') | continue
          let e := z - l.limit.value * x - k.limit.value * y + k.limit.value * l.limit.value
          let e := if upper == upper' then e else -e
          let violated := e < 0 || e == 0 && k.limit.strict && l.limit.strict
          if violated && best.all (e < ·.1) then
            best := some (e, .times k.source l.source, [k.fact, l.fact])
      if let some (_, source) := best then sources := [source]
      if d < 0 && u == w then
        -- (x - c) ^ 2 ≥ 0, where `c` is close enough to the value. The value itself could need long
        -- numbers, and they would become twice as long in each round.
        if let some c := (squareBits.map (near x)).find? fun c => z - 2 * c * x + c * c < 0 then
          sources := (.square ⟨-c.num, [(u, c.den)]⟩, []) :: sources
      else if u != w then
        if let (some uu, some ww) := (square u, square w) then
          -- (x - r * y) ^ 2 ≥ 0
          let (U, W) := (value uu, value ww)
          let r := if 0 < W then z / W else if z == 0 then 0 else (U + 1) / (2 * z)
          if let some r := (squareBits.map (near r)).find? fun r => U - 2 * r * z + r * r * W < 0 then
            let terms := [(u, (r.den : Int)), (w, -r.num)].mergeSort fun s t => s.1 ≤ t.1
            sources := (.square ⟨0, terms⟩, []) :: sources
    for (source, facts) in sources do
      let (new, s') := add s source facts
      s := s'
      if new then count := count + 1
  if count > 0 then return (true, s)
  -- Products of two inequalities, or of an equation and a term.
  let mut known : Array (RealSource × List (Nat × Dom) × Sign) := #[]
  let tell (known : Array (RealSource × List (Nat × Dom) × Sign)) (e : End) :=
    if known.size ≥ maxSigns || known.any (·.1 == e.source) then known
    else match sign e.source with
      | some x => known.push (e.source, [e.fact], x)
      | none => known
  for (_, m) in a.powers do
    for t in m do
      for upper in [true, false] do
        if let some e := endOf doms t upper then known := tell known e
  -- The signs of products.
  for (i, m) in a.powers do
    if m.length ≤ 2 then
      for upper in [true, false] do
        if let some e := endOf doms i upper then
          if e.limit.value == 0 then known := tell known e
  for b in a.bounds do
    if known.size ≥ 2 * maxSigns then break
    if b.source matches .integer _ then continue
    let facts ← match b.condition with
      | none => pure []
      | some (c, v) =>
        if (doms.getD c .any).point? == some (if v then 1 else 0) then pure [(c, Dom.bool v)] else continue
    if b.expression.terms.length > 20 then continue
    if let some x := sign b.source then known := known.push (b.source, facts, x)
  -- Those with a product that was in nothing so far come last.
  let mut later : Array (RealSource × List (Nat × Dom) × Linear × Bool) := #[]
  for i in [0:known.size] do
    if count ≥ maxPowerCuts then break
    let (source, facts, x) := known[i]!
    for j in [i:known.size] do
      let (source', facts', y) := known[j]!
      let sum := x.sum.mul y.sum
      let strict := x.strict && y.strict
      let some e := g.linearOf sum | continue
      if e.terms.any fun (t, _) => before.isSpare a t then
        later := later.push (.times source source', facts ++ facts', e, strict)
        continue
      let (new, s') := s.addCut a before (.times source source') (facts ++ facts') e time (strict := strict)
      s := s'
      if new then count := count + 1
    -- The other half of an equation is next to it.
    if h : i + 1 < known.size then
      let (source', facts', y) := known[i + 1]
      if x.sum.add y.sum == [] then
        for t in (a.powers.flatMap fun (i, m) => (i :: m).toArray).toList.eraseDups do
          for (l, r, z) in [(source, source', x), (source', source, y)] do
            let some e := g.linearOf (z.sum.mul (g.fraction t).sum) | continue
            if e.terms.any fun (t, _) => before.isSpare a t then
              later := later.push (.cancel l r (.term t), facts ++ facts', e, false)
              continue
            let (new, s') := s.addCut a before (.cancel l r (.term t)) (facts ++ facts') e time
            s := s'
            if new then count := count + 1
  if count == 0 then
    for (source, facts, e, strict) in later do
      if count ≥ maxPowerCuts then break
      let (new, s') := s.addCut a before source facts e time (strict := strict)
      s := s'
      if new then count := count + 1
  return (count > 0, s)
where
  square (t : Nat) : Option Nat := a.squares[t]?.filter fun i => !s.isSpare a i

/-- Give factors simple values near those in the solution of the simplex, one after the other, until
all products are linear. If that works out, the solution becomes one in which all products are
right. `hints` has values that are known to work. -/
def dive (s : Bounds) (a : Arithmetic) (fuel : Nat) (hints : Std.HashMap Nat Rat := {}) :
    Bool × Bounds := Id.run do
  let var (t : Nat) : Nat := a.varOf.getD t 0
  let size := s.simplex.value.size
  let start := s.simplex.work
  let mut t := s.simplex
  let failed (t : Simplex) : Bool × Bounds :=
    (false, { s with simplex := { s.simplex with work := t.work } })
  let mut left := a.powers.filter fun (i, _) => !s.isSpare a i
  for _ in [0:left.size + 1] do
    -- Products with at most one factor left are linear.
    let mut rest := #[]
    for (i, m) in left do
      let (k, open_) := m.foldr (init := ((1 : Rat), [])) fun u (k, open_) =>
        match pointOf t (var u) with
        | some q => (k * q, open_)
        | none => (k, u :: open_)
      if k == 0 || open_.isEmpty then
        let some t' := fix t (var i) (if k == 0 then 0 else k) | return failed t
        t := t'
      else if let [u] := open_ then
        let terms := [(var i, (k.den : Int)), (var u, -k.num)].mergeSort fun s t => s.1 ≤ t.1
        let (v, t') := t.addRow terms
        t := (t'.setBound v true { value := 0 }).setBound v false { value := 0 }
      else rest := rest.push (i, open_)
    let (.feasible, t') := t.solve fuel | return failed t
    t := t'
    left := rest
    if left.isEmpty then break
    if t.work > start + 20 * fuel then return failed t
    -- The factor that is in the most products.
    let mut counts : Std.HashMap Nat Nat := {}
    for (_, m) in left do
      for u in m do counts := counts.insert u (counts.getD u 0 + 1)
    let some (u, _) := counts.toList.foldl (init := (none : Option (Nat × Nat))) fun best c =>
      if best.all fun b => b.2 < c.2 || b.2 == c.2 && c.1 < b.1 then some c else best | return failed t
    let v := var u
    let x := t.settle.valueAt v
    let values := if let some q := hints[u]? then [q] else if t.isReal[v]! then [near x 3, near x 10, near x 30] else [(x.floor : Rat), (x.ceil : Rat)]
    let mut next : Option Simplex := none
    for q in values.eraseDups do
      if next.isNone then
        if let some t' := fix t v q then
          if let (.feasible, t') := t'.solve fuel then next := some t'
    let some t' := next | return failed t
    t := t'
  t := t.settle
  let mut value := (Array.range size).map t.valueAt
  for (i, m) in a.powers do
    if s.isSpare a i then value := value.set! (var i) (m.foldl (fun q u => q * value[var u]!) 1)
  return (true, { s with simplex := { s.simplex with
    value, shift := Array.replicate size 0, suspects := #[], work := t.work } })
where
  pointOf (t : Simplex) (v : Nat) : Option Rat := Span.point? ⟨t.lo[v]!, t.hi[v]!⟩
  /-- Give a variable one value, if that is within its bounds. -/
  fix (t : Simplex) (v : Nat) (q : Rat) : Option Simplex :=
    let S : Span := ⟨t.lo[v]!, t.hi[v]!⟩
    if (S.inter (.point q)).isEmpty then none
    else some ((t.setBound v true { value := q }).setBound v false { value := q })

/-- The most variables, conditions and monomials for looking for a point. -/
def maxVariables : Nat := 12
/-- The most variables if values can be roots, which only the engine for roots looks for. -/
def maxNearVariables : Nat := 40
def maxConditions : Nat := 80
def maxMonomials : Nat := 1500

/-- What holds in the cell, if it is only about a few real terms, with a number for each of these.
`different` has the equations that are false. -/
def conditions (a : Arithmetic) (g : Graph) (doms : Array Dom) (different : Array Nat) (most : Nat) :
    Option (Array Nat × Array (Polynomial × Condition)) := Id.run do
  let monomials : Std.HashMap Nat Monomial := a.powers.foldl (fun m (i, x) => m.insert i x) {}
  let polynomial (x : Linear) : Polynomial :=
    let const : Polynomial := if x.const == 0 then [] else [([], x.const)]
    x.terms.foldl (init := const) fun sum (t, c) => sum.add [(monomials.getD t [t], c)]
  let mut conditions : Array (Polynomial × Condition) := #[]
  let mut size := 0
  for b in a.bounds do
    let holds := b.condition.all fun (c, v) =>
      (doms.getD c .any).point? == some (if v then 1 else 0)
    if !holds then continue
    let x := polynomial b.expression
    size := size + x.length
    if conditions.size > maxConditions || size > maxMonomials then return none
    -- The other half of an equation comes next to it.
    if conditions.back?.any fun (y, c) => c == .nonneg && x.add y == [] then
      conditions := conditions.pop.push (x, .zero)
    else conditions := conditions.push (x, if b.value.strict then .pos else .nonneg)
  for e in different do
    if let ⟨.eq, [b, c]⟩ := g.nodes[e]! then
      if g.sorts[b]! == some .real then
        let x := (g.flatten ((g.quotients[b]!).add (g.quotients[c]!.scale (-1)))).sum
        conditions := conditions.push (polynomial x, .nonzero)
  let terms := ((conditions.toList.flatMap fun (x, _) => x.flatMap (·.1)) ++
    a.powers.toList.flatMap fun (_, m) => m).eraseDups
  if terms.length > most || terms.any fun t => g.sorts[t]! != some .real then return none
  let place : Std.HashMap Nat Nat := terms.zipIdx.foldl (fun m (t, i) => m.insert t i) {}
  for t in terms do
    let S := (doms.getD t .any).span
    if let some l := S.lo then
      conditions := conditions.push ([([], -l.value.num), ([t], l.value.den)], if l.strict then .pos else .nonneg)
    if let some h := S.hi then
      conditions := conditions.push ([([], h.value.num), ([t], -h.value.den)], if h.strict then .pos else .nonneg)
  return some (terms.toArray, conditions.map fun (x, c) =>
    (x.map fun (m, a) => ((m.map (place.getD · 0)).mergeSort, a), c))

/-- Look for values of all real terms that meet what holds in the cell. Returns the values of the
factors of products, and the work. -/
def sample (s : Bounds) (a : Arithmetic) (g : Graph) (doms : Array Dom) (different : Array Nat) :
    Option (Std.HashMap Nat Rat) × Nat :=
  match conditions a g doms different maxVariables with
  | none => (none, 1)
  | some (terms, conditions) =>
    let start := terms.map fun t => s.simplex.valueAt (a.varOf.getD t 0)
    let (found, work) := Sample.search conditions terms.size start
    (found.map fun point => terms.zipIdx.foldl (fun m (t, i) => m.insert t point[i]!) {}, work + 1)

/-- The same with values that are roots. Also returns the terms that the variables stand for. -/
def sampleNear (s : Bounds) (a : Arithmetic) (g : Graph) (doms : Array Dom) (different : Array Nat) :
    Option (Array Nat × List Near.Point) × Nat :=
  match conditions a g doms different maxNearVariables with
  | none => (none, 1)
  | some (terms, conditions) =>
    let start := terms.map fun t => s.simplex.valueAt (a.varOf.getD t 0)
    let (found, work) := Near.search conditions terms.size start
    (if found.isEmpty then none else some (terms, found), work + 1)

/-- A large part of the domain of a factor that the simplex shows to be empty, if its domain has no end
there. The search refutes that part, and then the domain has one. -/
def probe (s : Bounds) (a : Arithmetic) (doms : Array Dom) (fuel : Nat) : Option (Nat × Dom) := do
  let atoms := (a.powers.toList.flatMap fun (x : Nat × Monomial) => x.2).eraseDups
  atoms.findSome? fun t => do
    let .real S := doms.getD t .any | none
    let v := a.varOf.getD t 0
    [(S.hi, true), (S.lo, false)].findSome? fun (l, upper) => do
      guard l.isNone
      let refuted (q : Rat) : Bool :=
        let q := if upper then q else -q
        let far : Bool := if upper then S.lo.any (q < ·.value) else S.hi.any (·.value < q)
        let t := s.simplex.setBound v upper { value := q }
        !far && (Span.isEmpty ⟨t.lo[v]!, t.hi[v]!⟩ || match (t.solve fuel).1 with
          | .infeasible .. => true
          | _ => false)
      let q ← ([1024, 32, 4, 1] : List Rat).foldl (init := none) fun best q =>
        if (best.isSome || q == 1024) && refuted q then some q else best
      let q := if upper then q else -q
      return (t, .real (if upper then ⟨some { value := q }, none⟩ else ⟨none, some { value := q }⟩))

/-- A split for a product that is wrong in the solution of the simplex: a factor with a wide domain,
at a simple number near its value. -/
def splitPower (s : Bounds) (a : Arithmetic) (doms : Array Dom) : Option (Nat × Dom) := do
  if let some split := s.probe a doms 100 then return split
  let value (t : Nat) : Rat := s.simplex.valueAt (a.varOf.getD t 0)
  let powers := s.wrongPowers a
  let score (t : Nat) : Rat :=
    let S := (doms.getD t .any).span
    let x := (value t).abs + 1
    match S.lo, S.hi with
    | some l, some h => (h.value - l.value) / x
    | _, _ => 1000 * x
  -- Among the products that are most wrong.
  let atoms := (powers.toList.take 6).flatMap fun (m, _) =>
    (a.powers.find? (·.1 == m)).elim [] (·.2)
  let (t, _) ← atoms.eraseDups.foldl (init := (none : Option (Nat × Rat))) fun best t =>
    let r := score t
    if !(doms.getD t .any matches .real _) || r < 1 / (2 ^ 40 : Nat) then best
    else if best.all (·.2 < r) then some (t, r) else best
  let S := (doms.getD t .any).span
  let x := value t
  let q := match S.lo, S.hi with
    | some l, some h =>
      let d := (h.value - l.value) / 8
      let x := max (l.value + d) (min (h.value - d) x)
      simplest (x - d / 2) (x + d / 2)
    | some l, none => if x - l.value < 1 then near (l.value + 1) 3 else near x 3
    | none, some h => if h.value - x < 1 then near (h.value - 1) 3 else near x 3
    | none, none => near x 3
  return (t, .real (if x ≤ q then ⟨none, some { value := q }⟩ else ⟨some { value := q }, none⟩))

end Bounds

end Eremos.Cover
