import Eremos.Cover.Play

/-!
# Quantifiers as a game

A formula about real numbers with quantifiers is a game. The variables are chosen in the order in which
they are bound. One player chooses those that exist and wants the formula to hold, and the other one
chooses the others and wants it to be false.

The players take turns, and each looks for a move with which they can still win if the other one plays
badly from then on (`Player.query`). They only know which conditions hold for the variables that were
chosen before, and not their values. If there is no such move, then some of these conditions are
the reason. The player before has won if they hold, so the variables that they chose can be eliminated
from the conditions, as in Fourier and Motzkin's method, or in Loos and Weispfenning's if there would be too
many. That gives a condition on the variables before, which is a `Rule` for the winner. The other
player learns to avoid it, and chooses again.

This is the idea of Bjørner and Janota's *Playing with quantified satisfaction* (LPAR 2015). What
differs is what comes of it: the rules say which instances refute the formula or its negation, and the
search for covers uses these. So nothing here has to be proven.
-/

namespace Eremos.Cover.Game

/-- What is known of a variable. The level says when it is chosen. The player who wants the formula to
hold chooses at odd levels. Constants have level `1`, and rows of the simplex have `0`. -/
structure Info where
  level : Nat := 0
  sort : Srt := .real
  origin : Origin := .sum
deriving Inhabited

/-! ## From a problem to a game -/

structure Builder where
  problem : Problem
  sorts : Array (Option Srt)
  /-- Which nodes have a quantifier. -/
  quantified : Array Bool
  player : Player := {}
  infos : Array Info := #[]
  constants : Std.HashMap Nat Nat := {}
  variables : Std.HashMap Nat (List Nat) := {}
  /-- The gates for conjunctions. -/
  gates : Std.HashMap (Nat × Nat) Nat := {}
  /-- What was built already, by the scope and the node. -/
  formulas : Std.HashMap (Nat × Nat) Nat := {}
  numbers : Std.HashMap (Nat × Nat) (List (Nat × Quotient)) := {}
  scopes : Nat := 1
  /-- How long all sums are together. -/
  size : Nat := 0

abbrev BuildM := StateT Builder Option

/-- The variables that stand for the bound ones, and a number for this. -/
structure Scope where
  number : Nat := 0
  vars : List ((Nat × Srt) × Nat) := []
  level : Nat := 1

private def withPlayer {α : Type} (f : Player → α × Player) : BuildM α := do
  let { player, .. } ← get
  modify ({ · with player := {} })
  let (a, player) := f player
  modify ({ · with player })
  return a

/-- A new variable, which must be real or Boolean. -/
private def newVariable (sort : Srt) (level : Nat) (origin : Origin) : BuildM Nat := do
  unless sort matches .real | .bool do failure
  let x ← withPlayer (·.addNumber)
  modify fun b => { b with
    infos := (b.infos ++ Array.replicate (x - b.infos.size) default).push { level, sort, origin } }
  return x

private def constant (node : Nat) (sort : Srt) : BuildM Nat := do
  if let some x := (← get).constants[node]? then return x
  let x ← newVariable sort 1 (.constant node)
  modify fun b => { b with constants := b.constants.insert node x }
  return x

private def andOf (a b : Nat) : BuildM Nat := do
  if a == 0 then return b
  if b == 0 then return a
  if a == 1 || b == 1 || a == b ^^^ 1 then return 1
  if a == b then return a
  let key := (min a b, max a b)
  if let some l := (← get).gates[key]? then return l
  let v ← withPlayer (·.fresh (.both a b))
  let l := 2 * v
  withPlayer fun s =>
    ((), ((s.addClause #[l ^^^ 1, a]).addClause #[l ^^^ 1, b]).addClause #[l, a ^^^ 1, b ^^^ 1])
  modify fun s => { s with gates := s.gates.insert key l }
  return l

private def orOf (a b : Nat) : BuildM Nat := do return (← andOf (a ^^^ 1) (b ^^^ 1)) ^^^ 1

/-- The most cases for the value of a real term, and the most terms of a `distinct`. -/
private def maxCases : Nat := 64
private def maxDistinct : Nat := 30

/-- How long all sums together may be. There can be a sum for each part of a long one. -/
private def maxSize : Nat := 500000

mutual

/-- The values of a real term, each with the literal that says when it has it. -/
private partial def number (scope : Scope) (i : Nat) : BuildM (List (Nat × Quotient)) := do
  if let some cases := (← get).numbers[(scope.number, i)]? then return cases
  let n := (← get).problem.nodes[i]!
  let combine (a b : Nat) (f : Quotient → Quotient → Option Quotient) : BuildM (List (Nat × Quotient)) := do
    let (xs, ys) := (← number scope a, ← number scope b)
    if xs.length * ys.length > maxCases then failure
    let mut all := []
    for (l, x) in xs do
      for (m, y) in ys do
        let some z := f x y | failure
        all := (← andOf l m, z) :: all
    return all
  let cases ← match n.op, n.args with
    | .real q, [] => pure [(0, Quotient.const q)]
    | .const _ .real, [] => pure [(0, .term (← constant i .real))]
    | .var l s, [] => match scope.vars.lookup (l, s) with
      | some x => pure [(0, .term x)]
      | none => failure
    | .realAdd, [a, b] => combine a b fun x y => some (x.add y)
    | .realMul, [a, b] => combine a b fun x y => match x.const?, y.const? with
      | some q, _ => some (y.scale q)
      | _, some q => some (x.scale q)
      | _, _ => none
    | .realDiv, [a, b] => combine a b fun x y => match y.const? with
      | some q => if q == 0 then none else some (x.scale (1 / q))
      | none => none
    | .ite, [c, a, b] =>
      if (← get).quantified[c]! then failure
      let l ← formula scope c true
      let first ← (← number scope a).mapM fun (m, x) => return (← andOf l m, x)
      let second ← (← number scope b).mapM fun (m, x) => return (← andOf (l ^^^ 1) m, x)
      let all := first ++ second
      if all.length > maxCases then failure
      pure all
    | _, _ => failure
  let cases := cases.filter (·.1 != 1)
  let size := cases.foldl (fun n (_, x) => n + x.sum.terms.length) (← get).size
  if size > maxSize then failure
  modify fun b => { b with size, numbers := b.numbers.insert (scope.number, i) cases }
  return cases

/-- The literal that says that `a` is less than `b`, or at most if not `strict`. -/
private partial def compare (scope : Scope) (a b : Nat) (strict : Bool) : BuildM Nat := do
  let mut all := 1
  for (l, x) in ← number scope a do
    for (m, y) in ← number scope b do
      let sum := (y.sum.scale x.den).sub (x.sum.scale y.den)
      let c ← withPlayer (·.literal (.positive sum strict))
      all ← orOf all (← andOf (← andOf l m) c)
  return all

/-- The literal that says that a formula is true, or that it is false if not `holds`. A quantifier
has a new variable for each place where it occurs, so the literal can only be used where it is asserted. -/
private partial def formula (scope : Scope) (i : Nat) (holds : Bool) : BuildM Nat := do
  let quantified := (← get).quantified[i]!
  if !quantified then
    if let some l := (← get).formulas[(scope.number, i)]? then return if holds then l else l ^^^ 1
    let l ← build scope i true
    modify fun b => { b with formulas := b.formulas.insert (scope.number, i) l }
    return if holds then l else l ^^^ 1
  build scope i holds

private partial def build (scope : Scope) (i : Nat) (holds : Bool) : BuildM Nat := do
  let b ← get
  let n := b.problem.nodes[i]!
  let isBool (a : Nat) : Bool := b.sorts[a]! == some .bool
  let sign (l : Nat) : Nat := if holds then l else l ^^^ 1
  match n.op, n.args with
  | .bool v, [] => return if v == holds then 0 else 1
  | .const _ .bool, [] =>
    let x ← constant i .bool
    withPlayer (·.literal (.flag x holds))
  | .var l s, [] => match scope.vars.lookup (l, s) with
    | some x => withPlayer (·.literal (.flag x holds))
    | none => failure
  | .not, [a] => formula scope a !holds
  | .and, [a, b] | .or, [a, b] =>
    let l ← formula scope a holds
    let m ← formula scope b holds
    if (n.op matches .and) == holds then andOf l m else orOf l m
  | .ite, [c, a, b] =>
    andOf (← orOf (← formula scope c false) (← formula scope a holds))
      (← orOf (← formula scope c true) (← formula scope b holds))
  | .eq, [a, b] =>
    if isBool a then
      -- This is false if the first one is true and the second one false, or the other way around.
      orOf (← andOf (← formula scope a true) (← formula scope b holds))
        (← andOf (← formula scope a false) (← formula scope b !holds))
    else return sign (← andOf (← compare scope a b false) (← compare scope b a false))
  | .realLe, [a, b] => return sign (← compare scope a b false)
  | .distinct, args =>
    if args.length > maxDistinct || args.any isBool then failure
    let mut all := 0
    let mut rest := args
    for a in args do
      rest := rest.drop 1
      for b in rest do
        all ← andOf all (← orOf (← compare scope a b true) (← compare scope b a true))
    return sign all
  | .forall l s, [body] =>
    -- Whoever wants it to be false chooses the variable, as early as possible.
    let level := if (scope.level % 2 == 1) == holds then scope.level + 1 else scope.level
    let x ← newVariable s level (.bound i scope.vars)
    modify fun b => { b with
      variables := b.variables.insert i (x :: b.variables.getD i []), scopes := b.scopes + 1 }
    formula { number := b.scopes, vars := ((l, s), x) :: scope.vars, level } body holds
  | _, _ => failure

end

/-- The literal that says that all assertions hold. -/
private def buildAll (p : Problem) : BuildM Nat := do
  -- The literal `0` is true.
  let v ← withPlayer (·.fresh .always)
  withPlayer fun s => ((), s.addClause #[2 * v])
  let mut all := 0
  for a in p.asserts do all ← andOf all (← formula {} a true)
  return all

/-! ## Values -/

/-- The values of the variables. -/
structure Position where
  numbers : Array Rat := #[]
  flags : Nat → Bool := fun _ => false

namespace Position

def valueOf (p : Position) (x : Linear) : Rat :=
  x.terms.foldl (init := (x.const : Rat)) fun sum (t, k) =>
    Rational.add sum (Rational.mul k (p.numbers.getD t 0))

end Position

/-- The variables of a condition. -/
def variablesOf : Condition → List Nat
  | .positive sum _ => sum.terms.map (·.1)
  | .flag x _ => [x]

/-! ## Elimination -/

/-- The coefficient of a variable. -/
def coefficient (x : Nat) : Condition → Int
  | .positive sum _ => (sum.terms.lookup x).getD 0
  | .flag .. => 0

/-- Leave out conditions that always hold, and those that others imply because they have the same terms. -/
private def tidy (cs : List Condition) : List Condition := Id.run do
  let mut flags := []
  let mut least : Std.HashMap (List (Nat × Int)) (Rat × Bool) := {}
  let mut order := #[]
  for c in cs do
    match c with
    | .flag .. => if !flags.contains c then flags := c :: flags
    | .positive sum strict =>
      if sum.terms.isEmpty then continue
      let g : Int := sum.divisor
      let terms := sum.terms.map fun (t, k) => (t, k / g)
      let const := mkRat sum.const g.toNat
      match least[terms]? with
      | none =>
        order := order.push terms
        least := least.insert terms (const, strict)
      | some (other, isStrict) =>
        if const < other || const == other && strict && !isStrict then
          least := least.insert terms (const, strict)
  return flags ++ order.toList.map fun terms =>
    let (const, strict) := least[terms]!
    .positive { const := const.num, terms := terms.map fun (t, k) => (t, k * const.den) } strict

/-- The sum of two conditions without a variable that has a positive coefficient in the first one and a
negative one in the second. -/
private def resolve (x : Nat) : Condition → Condition → Option Condition
  | .positive a s, .positive b t =>
    let k := (a.terms.lookup x).getD 0
    let l := (b.terms.lookup x).getD 0
    some (.positive ((a.scale (-l)).add (b.scale k)) (s || t))
  | _, _ => none

/-- How many conditions more than by the choice of one bound may come from all pairs of bounds. -/
private def maxMore : Int := 1

/-- Eliminate a real variable: conditions on the others that say that it has a value, and that hold at a
position where the given ones do. -/
private def eliminate (p : Position) (x : Nat) (cs : List Condition) : List Condition :=
  let (here, others) := cs.partition (coefficient x · != 0)
  let (lower, upper) := here.partition (0 < coefficient x ·)
  if lower.isEmpty || upper.isEmpty then others
  else if (lower.length * upper.length : Int) ≤ lower.length + upper.length - 1 + maxMore then
    tidy (others ++ lower.flatMap fun l => upper.filterMap (resolve x l ·))
  else
    -- The greatest lower bound at the position. The others stay below it.
    let boundOf : Condition → Rat × Bool
      | .positive sum strict => (p.numbers.getD x 0 - p.valueOf sum / (sum.terms.lookup x).getD 1, strict)
      | _ => (0, false)
    let best := lower.foldl (init := lower.head!) fun best l =>
      let ((q, s), (r, t)) := (boundOf l, boundOf best)
      if r < q || r == q && s && !t then l else best
    let below := lower.filterMap fun l => match l, best with
      | .positive a s, .positive b t =>
        if l == best then none
        else
          let (k, m) := ((a.terms.lookup x).getD 1, (b.terms.lookup x).getD 1)
          some (.positive ((a.scale m).sub (b.scale k)) (s && !t))
      | _, _ => none
    tidy (others ++ below ++ upper.filterMap (resolve x best ·))

/-- Eliminate variables, those first for which it leaves the fewest conditions. Returns the moves in the
order in which they are made, which is the other one. -/
private partial def eliminateAll (p : Position) (xs : List Nat) (cs : List Condition) (moves : List Move) :
    List Move × List Condition :=
  let cost (x : Nat) : Int :=
    let (l, u) := cs.foldl (init := ((0 : Int), (0 : Int))) fun (l, u) c =>
      let k := coefficient x c
      (if 0 < k then l + 1 else l, if k < 0 then u + 1 else u)
    l * u - l - u
  match xs with
  | [] => (moves, cs)
  | x :: rest =>
    let (best, _) := rest.foldl (init := (x, cost x)) fun (y, c) z =>
      let d := cost z
      if d < c then (z, d) else (y, c)
    let here := cs.filter fun c => (variablesOf c).contains best
    let left := if here.any (· matches .flag ..) then cs.filter fun c => !(variablesOf c).contains best
      else eliminate p best cs
    eliminateAll p (xs.filter (· != best)) left ({ var := best, conditions := here } :: moves)

/-! ## Playing -/

/-- A game that can go on. -/
structure Match where
  player : Player
  infos : Array Info
  /-- The literal that says that the formula holds. -/
  root : Nat
  /-- The last level that has a variable. -/
  last : Nat
  /-- The level of the last variable in each condition, by the variables of the clauses. -/
  levels : Array Nat := #[]
  rules : Array Rule := #[]
  /-- Where the variables of the problem are. -/
  variables : Std.HashMap Nat (List Nat) := {}
  /-- Who has won: whoever wants the formula to hold, or the other one. -/
  winner : Option Bool := none
  /-- The level of the next move, and the moves before it. -/
  level : Nat := 1
  position : Position := {}
  /-- Whether it cannot go on, because the numbers are too long. -/
  stuck : Bool := false
deriving Inhabited

namespace Match

def levelOf (m : Match) (c : Condition) : Nat :=
  (variablesOf c).foldl (init := 0) fun n x => max n m.infos[x]!.level

/-- Find out the levels of new conditions. -/
private def updateLevels (m : Match) : Match :=
  let new := (Array.range' m.levels.size (m.player.atoms.size - m.levels.size)).map fun v =>
    ((m.player.condition (2 * v)).map m.levelOf).getD 0
  { m with levels := m.levels ++ new }

/-- What holds at a position before a level. -/
private def before (m : Match) (p : Position) (level : Nat) : Array Nat :=
  m.levels.size.fold (init := #[]) fun v _ known =>
    let l := m.levels[v]
    if l == 0 || l ≥ level then known
    else
      let holds := match m.player.atoms[v]! with
        | .both .. | .always => true
        | .flag x => p.flags x
        | .bound terms _ limit =>
          let x := p.valueOf { terms }
          limit.value < x || x == limit.value && !limit.strict
      known.push (if holds then 2 * v else 2 * v + 1)

/-- Play until somebody wins, or until this much work is done. -/
partial def run (m : Match) (limit : Nat) : Match := Id.run do
  let { level, position := p, .. } := m
  let wants := level % 2 == 1
  let goal := if wants then m.root else m.root ^^^ 1
  let m := m.updateLevels
  let known := m.before p level
  let { player, .. } := m
  let m := { m with player := {} }
  let (answer, player) := player.query goal known p.numbers (limit - player.work)
  let m := { m with player }
  match answer with
  | .limit => return { m with stuck := m.player.work ≤ limit }
  | .values numbers flags =>
    if level > m.last then return { m with stuck := true }
    return { m with position := { numbers, flags }, level := level + 1 }.run limit
  | .refuted core =>
    let mut m := m
    let mut cs := tidy ((core.filter (· != goal)).filterMap m.player.condition).toList
    repeat
      let top := cs.foldl (init := 0) fun n c => max n (m.levelOf c)
      if top == 0 then return { m with winner := some !wants }
      if (top % 2 == 1) == wants then
        -- The player avoids this from now on.
        let mut clause := #[goal ^^^ 1]
        for c in cs do
          let { player, .. } := m
          m := { m with player := {} }
          let (l, player) := player.literal c
          m := { m with player }
          clause := clause.push (l ^^^ 1)
        let { player, .. } := m
        m := { m with player := {} }
        m := { m with player := player.want clause }
        return { m with level := top }.run limit
      let xs := (cs.flatMap variablesOf).eraseDups.filter fun x => m.infos[x]!.level == top
      let (moves, left) := eliminateAll p xs cs []
      m := { m with rules := m.rules.push { guard := left, moves } }
      cs := left
    return m

/-- The strategy of whoever has won. -/
def strategy (m : Match) (holds : Bool) : Strategy :=
  { holds, origins := m.infos.map (·.origin), sorts := m.infos.map (·.sort)
    variables := m.variables, rules := m.rules }

end Match

/-- The game for a problem with quantifiers, if it is about real numbers and Booleans alone. -/
def Match.start (p : Problem) : Option Match := do
  let quantified := p.nodes.foldl (init := Array.mkEmpty p.nodes.size) fun all n =>
    all.push (n.op matches .forall .. || n.args.any fun a => all.getD a false)
  guard (quantified.contains true)
  let (root, b) ← (buildAll p).run { problem := p, sorts := p.sorts, quantified }
  let last := b.infos.foldl (init := 1) fun n i => max n i.level
  let infos := b.infos ++ Array.replicate (b.player.rows.rowOf.size - b.infos.size) default
  return { player := b.player, infos, root, last, variables := b.variables }

/-! ## Following a strategy -/

/-- What a strategy says for a quantifier that is true: what to put for its variables and for those of the
ones directly inside, unless it was asked for that before. `values` has the values of the nodes. -/
def Strategy.choose (s : Strategy) (g : Graph) (values : Nat → Option Val) (q : Nat) : Option (List Choice) :=
  let (first, env) := g.originals.getD q (q, [])
  let candidates := s.variables.getD first []
  let length := (g.variables first).1.length
  candidates.findSome? fun x =>
    match (s.origins.getD x .sum : Origin) with
    | .bound _ outer =>
      -- The node for each variable that is chosen before. One that does not occur in the quantifier has none.
      let before := outer.filterMap fun (v, y) => (env.lookup v).map (y, ·)
      follow before (inside x length first) fun choices => !g.chosen.contains (q, choices)
    | _ => none
where
  /-- The variables of a quantifier and of those directly inside. -/
  inside (x : Nat) : Nat → Nat → List Nat
    | 0, _ => []
    | more + 1, i => match g.nodes[i]! with
      | ⟨.forall _ _, [body]⟩ =>
        let next := (s.variables.getD body []).find? fun y => match (s.origins.getD y .sum : Origin) with
          | .bound _ outer => outer.head?.any (·.2 == x)
          | _ => false
        match next with
        | some y => x :: inside y more body
        | none => [x]
      | _ => []
  /-- What the first rule says whose guard holds, if that is new. -/
  follow (before : List (Nat × Nat)) (chain : List Nat) (isNew : List Choice → Bool) :
      Option (List Choice) := Id.run do
    let nodeOf (y : Nat) : Option Nat := match s.origins[y]? with
      | some (.constant i) => some i
      | _ => before.lookup y
    let realAt (i : Nat) : Rat := match values i with
      | some (.real q) => q
      | _ => 0
    let valueOf (x : Quotient) : Rat :=
      x.sum.terms.foldl (init := (x.sum.const : Rat)) (fun sum (t, k) => sum + k * realAt t) / x.den
    let termOf (made : Std.HashMap Nat Choice) (y : Nat) : Option Quotient := match made[y]? with
      | some (.number x) => some x
      | some _ => none
      | none => (nodeOf y).map fun i => g.quotients[i]!
    let sumOf (made : Std.HashMap Nat Choice) (sum : Linear) : Option Quotient :=
      sum.terms.foldl (init := some (.const sum.const)) fun x (y, k) => do
        return (← x).add ((← termOf made y).scale k)
    -- This is not known if there is a variable without a node.
    let holds : Condition → Option Bool
      | .flag y v => (nodeOf y).map fun i => values i == some (.bool v)
      | .positive sum strict => (sumOf {} sum).map fun x =>
        let q := valueOf x
        0 < q || !strict && q == 0
    let complete (made : Std.HashMap Nat Choice) : List Choice :=
      chain.map fun x => match made[x]?, s.sorts[x]? with
        | some c, _ => c
        | none, some .bool => .flag false
        | none, _ => .number (.const 0)
    let put (r : Rule) : Std.HashMap Nat Choice := Id.run do
      let mut made : Std.HashMap Nat Choice := {}
      for m in r.moves do
        if let some (.flag _ v) := m.conditions.head? then
          made := made.insert m.var (.flag v)
          continue
        -- The closest bounds, with their values and whether they are strict.
        let mut lower : Option (Quotient × Rat × Bool) := none
        let mut upper : Option (Quotient × Rat × Bool) := none
        for c in m.conditions do
          let .positive sum strict := c | continue
          let k := coefficient m.var c
          let some rest := sumOf made (sum.sub ((Linear.term m.var).scale k)) | continue
          let x := rest.scale (-1 / (k : Rat))
          let q := valueOf x
          let isCloser (other : Rat) (isStrict : Bool) : Bool :=
            (if 0 < k then other < q else q < other) || q == other && strict && !isStrict
          if 0 < k then
            if lower.all fun (_, r, t) => isCloser r t then lower := some (x, q, strict)
          else if upper.all fun (_, r, t) => isCloser r t then upper := some (x, q, strict)
        let x : Quotient := match lower, upper with
          | some (x, _, false), _ | _, some (x, _, false) => x
          | some (x, _), some (y, _) => (x.add y).scale (1 / 2)
          | some (x, _), none => x.add (.const 1)
          | none, some (x, _) => x.add (.const (-1))
          | none, none => .const 0
        made := made.insert m.var (.number x)
      return made
    for r in s.rules do
      if !(r.moves.any fun m => chain.contains m.var) then continue
      let guards := r.guard.map holds
      if guards.contains (some false) then continue
      let choices := complete (put r)
      if isNew choices then return some choices
      -- The instance is there, and what is inside it comes next.
      if !guards.contains none then return none
    let choices := complete {}
    return if isNew choices then some choices else none

/-- The values that a strategy with which the formula holds gives to the constants, by their nodes. -/
def Strategy.constants (s : Strategy) (g : Graph) : List (Nat × Val) :=
  let all := s.origins.toList.zipIdx.filterMap fun (o, x) => match o, s.sorts[x]? with
    | .constant i, some _ => some (x, i)
    | _, _ => none
  let choices := Strategy.choose.follow s g (fun _ => none) [] (all.map (·.1)) fun _ => true
  (all.zip (choices.getD [])).map fun ((_, i), c) => match c with
    | .number x => (i, .real (x.const?.getD 0))
    | .flag v => (i, .bool v)

end Eremos.Cover.Game
