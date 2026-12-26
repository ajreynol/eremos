import Eremos.Cover.Arithmetic
import Eremos.Cover.Strategy

/-!
# A search for one move of a game

Finds values for the variables of a game such that clauses about conditions hold, given the truth of
some conditions (`Player.query`). If there are none, it says which of the given ones are needed. This is
conflict-driven clause learning with the simplex method. In contrast to `Eremos/Circuit/Sat.lean`,
there are thousands of small searches here, and new conditions between them.

The variable `v` of the clauses has the literals `2 * v` and `2 * v + 1`, and the second one is its
negation. The literal `0` is true.

Nothing here is proven.
-/

namespace Eremos.Cover.Game

namespace Player

/-- What a variable of the clauses says. -/
inductive Atom where
  /-- It says that both literals are true. -/
  | both (a b : Nat)
  /-- It is true. -/
  | always
  /-- A Boolean variable of the game. -/
  | flag (x : Nat)
  /-- The variable `row` of the simplex, which is the sum of these terms, has this lower bound. The first
  coefficient is positive, and the coefficients have no common divisor. -/
  | bound (terms : List (Nat × Int)) (row : Nat) (limit : Limit)
deriving Inhabited

end Player

structure Player where
  atoms : Array Player.Atom := #[]
  /-- The variable for each bound, and the one for each Boolean variable of the game. -/
  boundOf : Std.HashMap (List (Nat × Int) × Limit) Nat := {}
  flagOf : Std.HashMap Nat Nat := {}
  /-- The variable of the simplex for each sum. -/
  rowOf : Std.HashMap (List (Nat × Int)) Nat := {}
  /-- The rows of the simplex as they were added. Every search starts with these, because pivots make their
  numbers longer and longer. -/
  rows : Simplex := {}
  /-- The bounds in this search. -/
  bounds : Bounds := {}
  /-- For each literal, `1` if it is true, `2` if it is false, and otherwise `0`. -/
  value : ByteArray := .empty
  clauses : Array (Array Nat) := #[]
  /-- Clauses that a solution has to meet. The others follow from them and from what the variables mean. -/
  wanted : Array (Array Nat) := #[]
  /-- For each literal, the clauses to look at when it becomes false. -/
  watches : Array (Array Nat) := #[]
  trail : Array Nat := #[]
  starts : Array Nat := #[]
  /-- For each variable, the clause that made it true, plus one, and its level. Level `1` has what is
  given. -/
  cause : Array Nat := #[]
  level : Array Nat := #[]
  /-- How much of the trail has been followed, and how much of it the simplex knows. -/
  next : Nat := 0
  told : Nat := 0
  /-- How often each variable was in a conflict, where the last ones count most. -/
  activity : FloatArray := .empty
  bump : Float := 1
  /-- The last value of each variable: `1` if it was false. -/
  phase : ByteArray := .empty
  marks : ByteArray := .empty
  /-- How many steps were taken. -/
  work : Nat := 0
deriving Inhabited

namespace Player

@[inline] def isTrue (s : Player) (l : Nat) : Bool := s.value.get! l == 1
@[inline] def isFalse (s : Player) (l : Nat) : Bool := s.value.get! l == 2
@[inline] def isOpen (s : Player) (l : Nat) : Bool := s.value.get! l == 0

/-- A new variable of the clauses. -/
def fresh (s : Player) (a : Atom) : Nat × Player :=
  let v := s.atoms.size
  (v, { s with
    atoms := s.atoms.push a, value := (s.value.push 0).push 0, watches := (s.watches.push #[]).push #[]
    cause := s.cause.push 0, level := s.level.push 0, phase := s.phase.push 1, marks := s.marks.push 0
    activity := s.activity.push 0 })

/-- A new real variable of the game. These come first in the simplex. -/
def addNumber (s : Player) : Nat × Player :=
  let { rows, .. } := s
  let (v, rows) := rows.addVar true
  (v, { s with rows })

/-- Make a literal true. -/
@[inline] def assign (s : Player) (l cause level : Nat) : Player :=
  { s with
    value := (s.value.set! l 1).set! (l ^^^ 1) 2, trail := s.trail.push l
    cause := s.cause.set! (l / 2) cause, level := s.level.set! (l / 2) level }

/-- Go back to a level. -/
def backTo (s : Player) (level : Nat) : Player := Id.run do
  if level ≥ s.starts.size then return s
  let size := s.starts[level]!
  let mut s := s
  while s.trail.size > size do
    let l := s.trail.back!
    s := { s with
      trail := s.trail.pop, value := (s.value.set! l 0).set! (l ^^^ 1) 0
      phase := s.phase.set! (l / 2) (if l % 2 == 1 then 1 else 0) }
  let { bounds, .. } := s
  let s' := { s with bounds := {} }
  return { s' with
    starts := s'.starts.extract 0 level, next := min s'.next size, told := min s'.told size
    bounds := bounds.backtrack size }

/-- Add a clause at level `0`, or note that nothing meets all clauses, which makes the literal `1`
true too. -/
def addClause (s : Player) (literals : Array Nat) : Player := Id.run do
  let mut s := s.backTo 0
  if literals.any s.isTrue then return s
  let c := literals.foldl (init := #[]) fun c l =>
    if s.isFalse l || c.contains l then c else c.push l
  if c.any fun l => c.contains (l ^^^ 1) then return s
  if h : c.size = 0 then return { s with value := s.value.set! 1 1 }
  else if c.size == 1 then return s.assign c[0] 0 0
  else
    let k := s.clauses.size
    return { s with
      clauses := s.clauses.push c
      watches := (s.watches.modify c[0]! (·.push k)).modify c[1]! (·.push k) }

/-- Whether the clauses alone contradict each other. -/
def isRefuted (s : Player) : Bool := s.value.get! 1 == 1

/-- The literal for a condition. -/
def literal (s : Player) : Condition → Nat × Player
  | .flag x value => match s.flagOf[x]? with
    | some v => (2 * v + (if value then 0 else 1), s)
    | none =>
      let (v, s) := s.fresh (.flag x)
      (2 * v + (if value then 0 else 1), { s with flagOf := s.flagOf.insert x v })
  | .positive sum strict => Id.run do
    let (_, a) :: _ := sum.terms
      | return (if 0 < sum.const || !strict && sum.const == 0 then 0 else 1, s)
    let g : Int := sum.divisor * (if a < 0 then -1 else 1)
    let terms : List (Nat × Int) := sum.terms.map fun (t, k) => (t, k / g)
    -- `g * row + const ≥ 0` is an upper bound if `g` is negative, so its negation is a lower one.
    let limit : Limit := ⟨mkRat (-sum.const * g.sign) g.natAbs, if g < 0 then !strict else strict⟩
    let sign := if g < 0 then 1 else 0
    if let some v := s.boundOf[(terms, limit)]? then return (2 * v + sign, s)
    let mut s := s.backTo 0
    let row ← match terms, s.rowOf[terms]? with
      | [(t, 1)], _ => pure t
      | _, some r => pure r
      | _, none =>
        let { rows, .. } := s
        s := { s with rows := {} }
        let (r, rows) := rows.addRow terms
        s := { s with rows, rowOf := s.rowOf.insert terms r }
        pure r
    let (v, s') := s.fresh (.bound terms row limit)
    return (2 * v + sign, { s' with boundOf := s'.boundOf.insert (terms, limit) v })

/-- What a literal says. -/
def condition (s : Player) (l : Nat) : Option Condition := match s.atoms[l / 2]! with
  | .both .. | .always => none
  | .flag x => some (.flag x (l % 2 == 0))
  | .bound terms _ limit =>
    let sum : Linear := { const := -limit.value.num, terms := terms.map fun (t, k) => (t, k * limit.value.den) }
    some <| if l % 2 == 0 then .positive sum limit.strict else .positive (sum.scale (-1)) !limit.strict

/-! ## Following what is true -/

/-- The first position from `k` on of a literal that is not false, or the size. -/
private partial def another (value : ByteArray) (c : Array Nat) (k : Nat) : Nat :=
  if h : k < c.size then if value.get! c[k] != 2 then k else another value c (k + 1) else k

/-- Look at the clauses in `list` from `i` on that watch the literal `f`, which is false. `kept` are those
that go on doing so. Returns a clause that is false, plus one, or `0`. -/
private partial def follow (s : Player) (f : Nat) (list : Array Nat) (i : Nat) (kept : Array Nat) :
    Nat × Array Nat × Player :=
  if h : i < list.size then
    let k := list[i]
    let { clauses, .. } := s
    let s := { s with clauses := #[] }
    let c := clauses[k]!
    let clauses := clauses.set! k #[]
    let c := if c[0]! == f then c.swapIfInBounds 0 1 else c
    let first := c[0]!
    if s.isTrue first then
      follow { s with clauses := clauses.set! k c } f list (i + 1) (kept.push k)
    else
      let j := another s.value c 2
      if j < c.size then
        let c := c.swapIfInBounds 1 j
        let l := c[1]!
        let s := { s with clauses := clauses.set! k c }
        follow { s with watches := s.watches.modify l (·.push k) } f list (i + 1) kept
      else
        let s := { s with clauses := clauses.set! k c }
        if s.isFalse first then (k + 1, kept ++ list.extract i, s)
        else follow (s.assign first (k + 1) s.starts.size) f list (i + 1) (kept.push k)
  else (0, kept, s)

/-- What a search has come to. -/
inductive Found where
  | nothing
  /-- All of these literals are false. -/
  | conflict (literals : Array Nat)
  /-- The numbers take too long. -/
  | limit
deriving Inhabited

/-- How many pivots to try. -/
private def maxPivots : Nat := 10000

/-- Follow what is true, first by the clauses and then by the bounds. -/
partial def propagate (s : Player) : Found × Player := Id.run do
  let start := s.told
  let mut s := s
  let mut k := s.next
  while k < s.trail.size do
    let f := s.trail[k]! ^^^ 1
    k := k + 1
    let { watches, .. } := s
    s := { s with watches := #[] }
    let list := watches[f]!
    s := { s with watches := watches.set! f #[], work := s.work + 1 + list.size }
    let (conflict, kept, s') := follow s f list 0 #[]
    s := s'
    -- A clause that comes to watch another literal is not in this list.
    s := { s with watches := s.watches.set! f kept }
    if conflict != 0 then return (.conflict s.clauses[conflict - 1]!, s)
  let { bounds, .. } := s
  s := { s with bounds := {}, next := k, told := k }
  let mut bounds := bounds
  let before := bounds.simplex.work
  let mut isNew := false
  for i in [start:k] do
    let l := s.trail[i]!
    if let .bound _ row limit := s.atoms[l / 2]! then
      let lower := l % 2 == 0
      bounds := bounds.tighten row lower (if lower then limit else limit.opposite) l (i + 1)
      isNew := true
      if bounds.clash.isSome then break
  if !isNew then return (.nothing, { s with bounds })
  let (found, bounds') := bounds.contradiction maxPivots
  s := { s with work := s.work + 5 + 20 * (bounds'.simplex.work - before) }
  if found.isEmpty then
    let isOpen := !bounds'.simplex.suspects.isEmpty
    return (if isOpen then .limit else .nothing, { s with bounds := bounds' })
  let used := bounds'.weaken found
  return (.conflict (used.map fun b => (b.why : Nat) ^^^ 1), { s with bounds := bounds' })

/-! ## Learning -/

/-- The given literals that imply that all of these are false. -/
private def coreOf (s : Player) (literals : Array Nat) : Array Nat := Id.run do
  let mut marks := s.marks
  let mut core := #[]
  for l in literals do marks := marks.set! (l / 2) 1
  let mut k := s.trail.size
  let first := s.starts.getD 0 s.trail.size
  while k > first do
    k := k - 1
    let l := s.trail[k]!
    let v := l / 2
    if marks.get! v == 0 then continue
    let c := s.cause[v]!
    if c == 0 then core := core.push l
    else for m in s.clauses[c - 1]! do
      if m != l then marks := marks.set! (m / 2) 1
  return core

/-- Resolve literals that are all false with their causes, until one of the last level is left. Returns
it, the others, and the variables that were involved. -/
private def resolve (s : Player) (literals : Array Nat) (level : Nat) :
    Nat × Array Nat × Array Nat × Player := Id.run do
  let { marks, .. } := s
  let s := { s with marks := .empty }
  let mut marks := marks
  let mut here := 0
  let mut others := #[]
  let mut involved := #[]
  let mut literals := literals
  let mut k := s.trail.size
  let mut last := 0
  repeat
    for l in literals do
      let v := l / 2
      if marks.get! v != 0 || s.level[v]! == 0 then continue
      marks := marks.set! v 1
      involved := involved.push v
      if s.level[v]! == level then here := here + 1 else others := others.push l
    repeat
      k := k - 1
      if marks.get! (s.trail[k]! / 2) != 0 && s.level[s.trail[k]! / 2]! == level then break
    last := s.trail[k]!
    here := here - 1
    if here == 0 then break
    let c := s.cause[last / 2]!
    if c == 0 then break
    literals := s.clauses[c - 1]!.filter (· != last)
  -- Leave out a literal whose cause has only others that are here.
  let kept := others.filter fun l =>
    let c := s.cause[l / 2]!
    c == 0 || s.clauses[c - 1]!.any fun m =>
      m / 2 != l / 2 && marks.get! (m / 2) == 0 && s.level[m / 2]! != 0
  for v in involved do marks := marks.set! v 0
  return (last ^^^ 1, kept, involved, { s with marks })

/-- Learn a clause from a conflict at this level, which is above `1`, and use it. -/
private def learn (s : Player) (literals : Array Nat) (level : Nat) : Player := Id.run do
  let (first, others, involved, s) := s.resolve literals level
  let mut s := s
  let { activity, .. } := s
  s := { s with activity := .empty }
  let mut activity := activity
  for v in involved do activity := activity.set! v (activity.get! v + s.bump)
  let mut bump := s.bump * 1.05
  if bump > 1e100 then
    activity := ⟨activity.data.map (· * 1e-100)⟩
    bump := bump * 1e-100
  s := { s with activity, bump }
  let mut c := #[first] ++ others
  let mut back := 0
  for i in [1:c.size] do
    let l := s.level[c[i]! / 2]!
    if back < l then
      back := l
      c := c.swapIfInBounds 1 i
  s := s.backTo back
  if c.size == 1 then return s.assign first 0 0
  let k := s.clauses.size
  s := { s with
    clauses := s.clauses.push c
    watches := (s.watches.modify c[0]! (·.push k)).modify c[1]! (·.push k) }
  return s.assign first (k + 1) back

inductive Answer where
  /-- The values of the real variables, and the Boolean ones that are true. -/
  | values (numbers : Array Rat) (flags : Nat → Bool)
  /-- These of the given literals contradict the clauses. -/
  | refuted (core : Array Nat)
  | limit
deriving Inhabited

/-- For each literal, `1` if it is true in the solution that the simplex has, given the Boolean variables
that are true, and otherwise `2`. Conditions that were decided hold there. -/
private def valuesAt (s : Player) (numbers : Array Rat) : ByteArray :=
  s.atoms.size.fold (init := ByteArray.emptyWithCapacity (2 * s.atoms.size)) fun v _ value =>
    let holds : Bool := match s.atoms[v] with
      | .always => true
      | .both a b => value.get! a == 1 && value.get! b == 1
      | .flag _ => s.isTrue (2 * v) || s.isOpen (2 * v) && s.phase.get! v == 0
      | .bound _ row limit =>
        let x := numbers.getD row 0
        limit.value < x || x == limit.value && !limit.strict
    let (yes, no) : UInt8 × UInt8 := match holds with | true => (1, 2) | false => (2, 1)
    (value.push yes).push no

/-- A literal that has no value, and that could make the literal `l` true, which is false at `value`
although it should be true. -/
private partial def missing (s : Player) (value : ByteArray) (l : Nat) : Option Nat :=
  if value.get! l == 1 then none
  else match s.atoms[l / 2]!, l % 2 with
    | .both a b, 0 => if s.isOpen l then some l else s.missing value a <|> s.missing value b
    | .both a b, _ =>
      if s.isOpen l then some l
      else
        let (a, b) := (a ^^^ 1, b ^^^ 1)
        -- One that is true has to hold at `value` too. Otherwise, choose one.
        if s.isTrue a then s.missing value a
        else if s.isTrue b then s.missing value b
        else if s.isFalse a || s.isOpen b && s.activity.get! (a / 2) < s.activity.get! (b / 2) then some b
        else some a
    | _, _ => if s.isOpen l then some l else none

/-- What to decide next: a literal that would mend what is wrong at `value`. -/
private def decision (s : Player) (goal : Nat) (value : ByteArray) : Option Nat :=
  s.missing value goal <|> s.wanted.findSome? fun c =>
    if c.any (value.get! · == 1) then none
    else match c.find? s.isTrue with
      | some l => s.missing value l
      | none =>
        let choose (best : Option Nat) (l : Nat) : Option Nat :=
          if !s.isOpen l || best.any fun m => s.activity.get! (l / 2) ≤ s.activity.get! (m / 2) then best
          else some l
        c.foldl choose none

/-- Assume what is given, at level `1`. If that contradicts what is known already, returns a reason. -/
private def assume (s : Player) (assumed : Array Nat) : Option (Array Nat) × Player := Id.run do
  let mut s := { s with starts := #[s.trail.size] }
  for l in assumed do
    -- Two of them can contradict each other, or this one the clauses.
    if s.isFalse l then return (some ((s.coreOf #[l]).push l), s)
    if s.isOpen l then s := s.assign l 0 1
  return (none, s)

/-- `assumed` has the literal `goal` and others that are assumed. -/
private partial def search (s : Player) (goal : Nat) (assumed : Array Nat) (limit : Nat) : Answer × Player :=
  match s.propagate with
  | (.limit, s) => (.limit, s)
  | (.conflict literals, s) =>
    let level := literals.foldl (init := 0) fun n l => max n s.level[l / 2]!
    if level == 0 then (.refuted #[], { s with value := s.value.set! 1 1 })
    else if level == 1 then (.refuted (s.coreOf literals), s)
    else (s.backTo level |>.learn literals level).search goal assumed limit
  | (.nothing, s) =>
    if s.work > limit then (.limit, s)
    else if s.starts.isEmpty then
      -- This is the start, or a literal was learned that does not depend on what is given.
      match s.assume assumed with
      | (some core, s) => (.refuted core, s)
      | (none, s) => s.search goal assumed limit
    else
      let simplex := s.bounds.simplex.settle
      let numbers := (Array.range simplex.value.size).map simplex.valueAt
      let value := s.valuesAt numbers
      let s := { s with work := s.work + 10 + s.atoms.size / 4 }
      match s.decision goal value with
      | some l =>
        let s := { s with starts := s.starts.push s.trail.size }
        (s.assign l 0 s.starts.size).search goal assumed limit
      | none =>
        let flags := s.flagOf.fold (init := (∅ : Std.HashSet Nat)) fun all x v =>
          if value.get! (2 * v) == 1 then all.insert x else all
        (.values numbers flags.contains, s)

/-- Look for values with which the wanted clauses and the literal `goal` hold, and also the literals
`known`, which hold for the values `start`. -/
def query (s : Player) (goal : Nat) (known : Array Nat) (start : Array Rat) (limit : Nat) :
    Answer × Player := Id.run do
  let mut s := s.backTo 0
  if s.isRefuted then return (.refuted #[], s)
  let free := s.rows.rowOf.size
  let simplex := (s.rows.setValues (start.getD · 0)).evaluateRows
  s := { s with
    told := 0
    bounds := { simplex, differences := { enabled := false }
                whyLo := Array.replicate free 0, whyHi := Array.replicate free 0 } }
  return s.search goal (#[goal] ++ known) (s.work + limit)

/-- Add a clause that solutions have to meet. -/
def want (s : Player) (literals : Array Nat) : Player :=
  { s.addClause literals with wanted := s.wanted.push literals }

end Player

end Eremos.Cover.Game
