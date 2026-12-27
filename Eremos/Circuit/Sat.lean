import Eremos.Cover.Heap
import Eremos.Circuit.Numbers
import Eremos.Circuit.Queue
import Eremos.Circuit.Simplify

/-!
# Search for a model of clauses

This is conflict-driven clause learning. Nothing here is proven: a model is evaluated in the
problem, and a refutation is written down (`Log`), so that a proven checker can repeat it.

The variable `v` has the literals `2 * v` and `2 * v + 1`, and the second one is its negation. A
clause is a part of `arena`: its number in the log, its score, its size, and then its literals. It
is known by the position of its first literal, which is never `0`.
-/

namespace Eremos.Circuit

open Cover (Heap)

/-! ## Numbers that hold several others

An array holds a number below `2 ^ 63` without a pointer, so it is faster to pack two in one. The
sizes are written out, because the compiler only turns a division by a literal into a shift. -/

/-- A clause to look at if a literal is false: it holds if `other`, which it contains, is true. -/
@[inline] def Watch.make (clause other : Nat) (isPair : Bool) : Nat :=
  clause * 536870912 + other * 2 + (if isPair then 1 else 0)

@[inline] def Watch.clause (w : Nat) : Nat := w / 536870912
@[inline] def Watch.other (w : Nat) : Nat := (w / 2) &&& 268435455
/-- Whether the clause has two literals. -/
@[inline] def Watch.isPair (w : Nat) : Bool := w &&& 1 == 1

/-- The clause that made a literal true, or `0` for a decision, and the level. -/
@[inline] def Cause.make (clause level : Nat) : Nat := clause * 16777216 + level
@[inline] def Cause.clause (c : Nat) : Nat := c / 16777216
@[inline] def Cause.level (c : Nat) : Nat := c &&& 16777215

/-- The values of a literal, as numbers. -/
abbrev yes : UInt8 := 1
abbrev no : UInt8 := 2

/-- Says that a variable has no value in `Solver.target`. -/
abbrev noPhase : UInt8 := 2

/-! ## The state -/

/-- What propagation changes. -/
structure Values where
  /-- For each literal, `yes`, `no` or `0`. -/
  value : ByteArray
  /-- For each literal, the clauses to look at when it becomes false. -/
  watches : Array (Array Nat)
  arena : Array Nat
  /-- The literals that are true, in the order in which they became so. -/
  trail : Array Nat := #[]
  /-- Why and at which level each variable got its value (`Cause`). -/
  cause : Array Nat
  /-- The position of each variable in the trail. -/
  place : Array Nat
  /-- The first literal of the trail whose watches have not been followed. -/
  next : Nat := 0
  /-- A clause that is false, or `0`. -/
  conflict : Nat := 0
  /-- How many watches were looked at, which measures the time. -/
  visits : Nat := 0
deriving Inhabited

structure Solver extends Values where
  log : Log
  /-- The size of the trail at the start of each level, from level `1`. -/
  starts : Array Nat := #[]
  /-- The variables by activity, which the steady mode uses, and by time, which the other one uses. -/
  order : Heap
  queue : Queue
  /-- What activity adds. It grows, so older activity counts less. -/
  bump : Float := 1
  /-- The last value of each variable: `1` if it was false. -/
  phase : ByteArray
  /-- The values of the longest trail without a conflict since the last change of phases, like those in
  `phase`, and `noPhase` for a variable that it does not have. -/
  target : ByteArray
  /-- The literals of that trail. -/
  best : Array Nat := #[]
  /-- What the analysis of a conflict has found out about each variable. -/
  marks : ByteArray
  /-- The conflict in which a level was last seen. -/
  stamps : Array Nat
  /-- The number in the log of the clause that says that a literal of level `0` is true. -/
  units : Array Nat
  /-- How many literals of the trail have a number in `units`. -/
  explained : Nat := 0
  /-- Where the learned clauses start in `arena`. -/
  learned : Nat := 0
  conflicts : Nat := 0
  /-- What was done, for the statistics. `undone` counts the literals that were taken from the trail. -/
  decisions : Nat := 0
  undone : Nat := 0
  restarts : Nat := 0
  /-- Averages of the number of levels in learned clauses, over few and many of them. -/
  fast : Float := 0
  slow : Float := 0
  /-- Whether to restart rarely and stay close to `target`. -/
  steady : Bool := false
  /-- The conflicts at which to restart, change the mode, change phases and forget clauses. -/
  restartAt : Nat := 2
  modeAt : Nat := 1000
  rephaseAt : Nat := 1000
  reduceAt : Nat := 2000
  modes : Nat := 0
  rephases : Nat := 0
  reductions : Nat := 0
  luby : Nat := 0
  random : Nat := 2463534242
  /-- What the values of the variables say about numbers. -/
  numbers : Numbers := {}
  /-- Literals to make true before any other decision, unless they are false by then. -/
  leads : Array Nat := #[]
  /-- The first of them that may have no value. -/
  lead : Nat := 0
  /-- How many levels start with one of them. These come first. -/
  leading : Nat := 0
deriving Inhabited

namespace Values

@[inline] def level (s : Values) (v : Nat) : Nat := Cause.level s.cause[v]!

/-- Make a literal true. -/
@[inline] def assign (s : Values) (l clause level : Nat) : Values :=
  let v := l / 2
  -- Read the size before the trail grows. Otherwise Lean keeps the old one, and copies it.
  let size := s.trail.size
  { s with
    value := (s.value.set! l yes).set! (l ^^^ 1) no
    cause := s.cause.set! v (Cause.make clause level)
    place := s.place.set! v size
    trail := s.trail.push l }

/-- The first position from `k` on of a literal that is not false, or `0`. -/
partial def another (arena : Array Nat) (value : ByteArray) (k stop : Nat) : Nat :=
  if k < stop then
    if value.get! arena[k]! == no then another arena value (k + 1) stop else k
  else 0

/-- Move the entries of a list from `i` on to `j`, and drop what is left. -/
partial def close (list : Array Nat) (i j : Nat) : Array Nat :=
  if i == j then list
  else if h : i < list.size then close (list.set! j list[i]) (i + 1) (j + 1)
  else list.shrink j

/-- Follow the watches in `list` of the literal `f`, which is false, from the one with index `i`.
Those before `j` stay in the list. Then go on with the rest of the trail. The arguments are the
fields of `Values`: with them apart, Lean keeps them in registers. -/
partial def follow (f : Nat) (list : Array Nat) (i j level : Nat) (value : ByteArray)
    (watches : Array (Array Nat)) (arena trail cause place : Array Nat) (next visits : Nat) :
    Values :=
  if h : i < list.size then
    let w := list[i]
    let other := Watch.other w
    let known := value.get! other
    if known == yes then
      let list := if i == j then list else list.set! j w
      follow f list (i + 1) (j + 1) level value watches arena trail cause place next visits
    else
      let c := Watch.clause w
      if Watch.isPair w then
        if known == no then
          { value, arena, trail, cause, place, next, visits := visits + i, conflict := c
            watches := watches.set! f (close list i j) }
        else
          let list := if i == j then list else list.set! j w
          let v := other / 2
          let size := trail.size
          follow f list (i + 1) (j + 1) level
            ((value.set! other yes).set! (other ^^^ 1) no) watches arena
            (trail.push other) (cause.set! v (Cause.make c level)) (place.set! v size) next visits
      else
        let other := arena[c]! ^^^ arena[c + 1]! ^^^ f
        let known := value.get! other
        if known == yes then
          let list := list.set! j (Watch.make c other false)
          follow f list (i + 1) (j + 1) level value watches arena trail cause place next (visits + 2)
        else
          let k := another arena value (c + 2) (c + arena[c - 1]!)
          if k != 0 then
            let l := arena[k]!
            let arena := ((arena.set! c other).set! (c + 1) l).set! k f
            let watches := watches.modify l (·.push (Watch.make c other false))
            follow f list (i + 1) j level value watches arena trail cause place next (visits + 3)
          else if known == no then
            { value, arena, trail, cause, place, next, visits := visits + i, conflict := c
              watches := watches.set! f (close list i j) }
          else
            let list := if i == j then list else list.set! j w
            let v := other / 2
            let size := trail.size
            follow f list (i + 1) (j + 1) level
              ((value.set! other yes).set! (other ^^^ 1) no) watches arena
              (trail.push other) (cause.set! v (Cause.make c level)) (place.set! v size) next
              (visits + 3)
  else
    let visits := visits + i + 1
    let watches := watches.set! f (if i == j then list else list.shrink j)
    if h : next < trail.size then
      let f := trail[next] ^^^ 1
      let list := watches[f]!
      let watches := watches.set! f #[]
      follow f list 0 0 level value watches arena trail cause place (next + 1) visits
    else { value, watches, arena, trail, cause, place, next, visits }

end Values

namespace Solver

@[inline] def current (s : Solver) : Nat := s.starts.size

def propagate (s : Solver) : Solver :=
  let level := s.current
  if s.next < s.trail.size then
    -- The arrays must have one owner, or Lean copies them.
    let { value, watches, arena, trail, cause, place, next, visits, .. } := s.toValues
    let s := { s with toValues := default }
    let f := trail[next]! ^^^ 1
    let list := watches[f]!
    let watches := watches.set! f #[]
    { s with toValues :=
        Values.follow f list 0 0 level value watches arena trail cause place (next + 1) visits }
  else s

/-- Forget what became true after the first `size` literals. -/
partial def undo (size : Nat) (s : Solver) : Solver :=
  if s.trail.size ≤ size then { s with next := size, conflict := 0 }
  else
    let l := s.trail.back!
    let v := l / 2
    undo size { s with
      trail := s.trail.pop
      value := (s.value.set! l 0).set! (l ^^^ 1) 0
      phase := s.phase.set! v (if l &&& 1 == 1 then 1 else 0)
      order := s.order.insert v
      queue := s.queue.free v }

/-- Go back to a level. -/
def backTo (s : Solver) (level : Nat) : Solver :=
  if level < s.current then
    let size := s.starts[level]!
    let s := { s with undone := s.undone + (s.trail.size - size) }
    let { numbers, .. } := s
    let s := { s with numbers := {} }.undo size
    let s := { s with starts := s.starts.shrink level, numbers := numbers.backtrack size }
    if level < s.leading then { s with leading := level, lead := 0 } else s
  else { s with conflict := 0 }

/-! ## Clauses -/

/-- Add a clause with at least two literals. Its first two are watched. -/
def attach (s : Solver) (literals : Array Nat) (id score : Nat) : Solver :=
  let { arena, watches, .. } := s.toValues
  let s := { s with arena := #[], watches := #[] }
  let c := arena.size + 3
  let isPair := literals.size == 2
  let (l, m) := (literals[0]!, literals[1]!)
  let arena := ((arena.push id).push score).push literals.size
  { s with
    arena := literals.foldl (·.push ·) arena
    watches := (watches.modify l (·.push (Watch.make c m isPair))).modify m
      (·.push (Watch.make c l isPair)) }

/-- Add a clause, all of whose literals are false, and which has a number in the log. Goes back so far
that the clause makes a literal true, or that it is a conflict. -/
def addFalse (s : Solver) (literals : Array Nat) (id : Nat) : Solver := Id.run do
  let mut c := literals
  -- The two literals with the highest levels come first.
  for k in [0:2] do
    for i in [k + 1:c.size] do
      if s.level (c[i]! / 2) > s.level (c[k]! / 2) then c := c.swapIfInBounds k i
  let top := if c.size > 0 then s.level (c[0]! / 2) else 0
  let next := if c.size > 1 then s.level (c[1]! / 2) else 0
  if c.size > 1 then
    let s := (s.backTo (if next < top then next else top)).attach c id (4 * c.size + 2)
    let place := s.arena.size - c.size
    if next < top then return { s with toValues := s.toValues.assign c[0]! place next }
    return { s with conflict := place }
  let s := s.backTo 0
  if top > 0 then
    return { s with
      toValues := s.toValues.assign c[0]! 0 0, units := s.units.set! (c[0]! / 2) id }
  -- Nothing watches this clause. It only has to be there for the refutation.
  let { arena, .. } := s.toValues
  let s := { s with arena := #[] }
  let place := arena.size + 3
  return { s with arena := c.foldl (·.push ·) (((arena.push id).push 0).push c.size), conflict := place }

/-- Write down a clause about numbers. Its false literals of level `0` stay false, so they can go, and
different nodes can have the same literal. Gives the literals that are left, and the number. -/
def record (s : Solver) (c : Array Nat) : Array Nat × Nat × Solver :=
  let { marks, log, .. } := s
  let s := { s with marks := .empty, log := {} }
  let (log, id) := log.add c #[]
  let (d, hints, marks) := c.foldl (init := (#[], #[], marks)) fun (d, hints, marks) l =>
    let v := l / 2
    if marks.get! v != 0 then (d, hints, marks)
    else if s.value.get! l == no && s.level v == 0 && s.place[v]! < s.explained then
      (d, hints.push s.units[v]!, marks)
    else (d.push l, hints, marks.set! v 1)
  let marks := d.foldl (init := marks) fun marks l => marks.set! (l / 2) 0
  let (log, id) := if d.size == c.size then (log, id) else log.add d (hints.push id)
  (d, id, { s with log, marks })

/-- Make a literal true that a clause about numbers implies. -/
def imply (s : Solver) (l : Nat) (c : Array Nat) : Solver := Id.run do
  let known : UInt8 := s.value.get! l
  if s.conflict != 0 || known == yes then return s
  -- The clause before this one can have taken the search back.
  if c.any fun m => m != l && s.value.get! m != no then return s
  let (d, id, s) := s.record c
  if known == no then return s.addFalse d id
  if d.size == 1 then
    let s := s.backTo 0
    return { s with toValues := s.toValues.assign l 0 0, units := s.units.set! (l / 2) id }
  -- The clause is about the literal, and one of the highest level.
  let mut d := d.swapIfInBounds 0 ((d.idxOf? l).getD 0)
  for i in [2:d.size] do
    if s.level (d[i]! / 2) > s.level (d[1]! / 2) then d := d.swapIfInBounds 1 i
  let level := s.current
  let s := s.attach d id (4 * d.size + 2)
  let place := s.arena.size - d.size
  return { s with toValues := s.toValues.assign l place level }

/-- Look at what the values of the variables say about numbers. -/
def consult (s : Solver) : Solver :=
  let { numbers, .. } := s
  let s := { s with numbers := {} }
  let (found, numbers) := numbers.consult s.trail s.value s.queue.contains
  let s := { s with numbers, visits := s.visits + found.work }
  match found.conflict with
  | none => found.implied.foldl (init := s) fun s (l, c) => s.imply l c
  | some c =>
    let (d, id, s) := s.record c
    s.addFalse d id

/-- Write down for each new literal of level `0` that it is true. The clause that made it so says
it, together with the ones for the other literals. -/
def explain (s : Solver) : Solver := Id.run do
  let mut s := s
  for k in [s.explained:s.trail.size] do
    let l := s.trail[k]!
    let c := Cause.clause s.cause[l / 2]!
    if c != 0 then
      let mut hints := #[]
      for i in [c:c + s.arena[c - 1]!] do
        let m := s.arena[i]!
        if m != l then hints := hints.push s.units[m / 2]!
      let (log, id) := s.log.add #[l] (hints.push s.arena[c - 3]!)
      s := { s with log, units := s.units.set! (l / 2) id }
  return { s with explained := s.trail.size }

/-- The clause that is false at level `0` refutes everything. -/
def refute (s : Solver) : Solver := Id.run do
  let s := s.explain
  let c := s.conflict
  let mut hints := #[]
  for i in [c:c + s.arena[c - 1]!] do hints := hints.push s.units[s.arena[i]! / 2]!
  return { s with log := (s.log.add #[] (hints.push s.arena[c - 3]!)).1 }

/-! ## Learning from a conflict -/

-- As definitions, they are computed once.
private def growth : Float := 1.0526
private def largest : Float := 1e100
private def smallest : Float := 1e-100
private def fastRate : Float := 0.03
private def slowRate : Float := 1e-4
private def margin : Float := 1.1

/-- What the marks of a variable mean. -/
abbrev isInClause : UInt8 := 1
abbrev isImplied : UInt8 := 2
abbrev isNeeded : UInt8 := 3
abbrev isBumped : UInt8 := 4

/-- A conflict while it is analysed. -/
structure Analysis where
  marks : ByteArray
  /-- All variables with a mark. -/
  marked : Array Nat := #[]
  /-- The literals of the new clause below the current level. -/
  lower : Array Nat := #[]
  /-- The log's numbers of the clauses for literals of level `0`. -/
  units : Array Nat := #[]
  /-- Those of the clauses that were used at the current level, the last one first. -/
  used : Array Nat := #[]
  /-- The variables below the current level whose causes are used too. -/
  implied : Array Nat := #[]
  /-- How many marked variables of the current level are left to look at. -/
  open_ : Nat := 0
deriving Inhabited

/-- Mark the literals of a clause, other than that of the variable `skip`. -/
partial def markClause (s : Values) (units : Array Nat) (current skip i stop : Nat) (a : Analysis) :
    Analysis :=
  if i < stop then
    let l := s.arena[i]!
    let v := l / 2
    if v == skip || a.marks.get! v != 0 then markClause s units current skip (i + 1) stop a
    else
      let level := s.level v
      let a := { a with marks := a.marks.set! v isInClause, marked := a.marked.push v }
      markClause s units current skip (i + 1) stop <|
        if level == 0 then { a with units := a.units.push units[v]! }
        else if level == current then { a with open_ := a.open_ + 1 }
        else { a with lower := a.lower.push l }
  else a

/-- The last position of the trail before `k` with a marked variable. -/
partial def lastMarked (trail : Array Nat) (marks : ByteArray) (k : Nat) : Nat :=
  let k := k - 1
  if k == 0 || marks.get! (trail[k]! / 2) != 0 then k else lastMarked trail marks k

/-- Resolve the clause `c` with the causes of its literals, until one literal of the current level is
left. Also gives that literal. -/
partial def resolve (s : Values) (units : Array Nat) (current c skip k : Nat) (a : Analysis) :
    Analysis × Nat :=
  let a := { a with used := a.used.push s.arena[c - 3]! }
  let a := markClause s units current skip c (c + s.arena[c - 1]!) a
  let k := lastMarked s.trail a.marks k
  let l := s.trail[k]!
  let a := { a with open_ := a.open_ - 1 }
  if a.open_ == 0 then (a, l ^^^ 1)
  else resolve s units current (Cause.clause s.cause[l / 2]!) (l / 2) k a

/-- Whether a literal is false because other literals of the clause are. It is at a level of one of
them, and `depth` limits how far to look. -/
partial def follows (s : Values) (units stamps : Array Nat) (conflict depth v : Nat) (a : Analysis) :
    Bool × Analysis :=
  let c := Cause.clause s.cause[v]!
  if c == 0 || depth == 0 then (false, a) else go c (c + s.arena[c - 1]!) a
where
  go (i stop : Nat) (a : Analysis) : Bool × Analysis :=
    if i < stop then
      let u := s.arena[i]! / 2
      if u == v then go (i + 1) stop a
      else
        let mark := a.marks.get! u
        if mark == isInClause || mark == isImplied then go (i + 1) stop a
        else if mark == isNeeded then (false, a)
        else
          let level := s.level u
          let a := { a with marked := a.marked.push u }
          if level == 0 then
            go (i + 1) stop
              { a with marks := a.marks.set! u isImplied, units := a.units.push units[u]! }
          else if stamps[level]! != conflict then
            (false, { a with marks := a.marks.set! u isNeeded })
          else
            match follows s units stamps conflict (depth - 1) u a with
            | (true, a) => go (i + 1) stop
                { a with marks := a.marks.set! u isImplied, implied := a.implied.push u }
            | (false, a) => (false, { a with marks := a.marks.set! u isNeeded })
    else (true, a)

/-- Also mark the variables in the causes of a literal, and add them to those to bump. -/
partial def markCause (s : Values) (i stop : Nat) (a : Analysis) (bumped : Array Nat) :
    Analysis × Array Nat :=
  if i < stop then
    let v := s.arena[i]! / 2
    if a.marks.get! v == isInClause || a.marks.get! v == isBumped || s.level v == 0 then
      markCause s (i + 1) stop a bumped
    else
      markCause s (i + 1) stop
        { a with marks := a.marks.set! v isBumped, marked := a.marked.push v } (bumped.push v)
  else (a, bumped)

/-- Learn a clause from a conflict above level `0`, go back, and use it. -/
def learn (s : Solver) : Solver := Id.run do
  let current := s.current
  let conflicts := s.conflicts + 1
  let { toValues := values, marks, units, stamps, order, queue, log, .. } := s
  let s := { s with marks := .empty, units := #[], stamps := #[], order := .ofSize 0, queue := default, log := {} }
  let c := values.conflict
  let (a, first) := resolve values units current c (values.cause.size) values.trail.size { marks }
  -- Which levels it has.
  let mut stamps := stamps
  let mut levels := 1
  for l in a.lower do
    let level := values.level (l / 2)
    if stamps[level]! != conflicts then
      stamps := stamps.set! level conflicts
      levels := levels + 1
  let mut a := a
  let mut bumped := a.marked
  let mut kept := #[first]
  for l in a.lower do
    let v := l / 2
    let (isImplied, a') := follows values units stamps conflicts 100 v { a with lower := #[] }
    a := a'
    if isImplied then a := { a with implied := a.implied.push v } else kept := kept.push l
  -- Variables that nearly made it into the clause count too.
  for l in kept do
    let c := Cause.clause values.cause[l / 2]!
    if c != 0 then
      let (a', bumped') := markCause values c (c + values.arena[c - 1]!) a bumped
      a := a'
      bumped := bumped'
  -- A checker repeats the clauses in the order in which they made literals true.
  let implied := (a.implied.map fun v => values.place[v]! * 65536 * 65536 + v).qsort (· < ·)
  let mut hints := a.units
  for x in implied do
    let v := x &&& 4294967295
    hints := hints.push values.arena[Cause.clause values.cause[v]! - 3]!
  hints := a.used.foldr (fun id hints => hints.push id) hints
  let (log, id) := log.add kept hints
  -- Go back to the last level below, where the clause makes its first literal true.
  let mut back := 0
  for i in [1:kept.size] do
    let level := values.level (kept[i]! / 2)
    if back < level then
      back := level
      kept := kept.swapIfInBounds 1 i
  let mut order := order
  let mut queue := queue
  let mut bump := s.bump
  if s.steady then
    for v in bumped do if values.level v != 0 then order := order.bump v bump
    bump := bump * growth
    if bump > largest then
      order := order.rescale smallest
      bump := bump * smallest
  else
    -- They keep their order.
    let sorted := (bumped.map fun v => queue.time[v]! * 65536 * 65536 + v).qsort (· < ·)
    for x in sorted do
      let v := x &&& 4294967295
      if values.level v != 0 then queue := queue.bump v false
  let mut marks := a.marks
  for v in a.marked do marks := marks.set! v 0
  let glue := levels.toFloat
  let mut s := { s with
    toValues := values, marks, units, stamps, order, queue, log, bump, conflicts
    fast := s.fast + fastRate * (glue - s.fast)
    slow := s.slow + (if conflicts < 10000 then 1 / (conflicts.toFloat + 1) else slowRate) *
      (glue - s.slow) }
  s := s.backTo back
  if kept.size == 1 then
    return { s with toValues := s.toValues.assign first 0 0, units := s.units.set! (first / 2) id }
  s := s.attach kept id (levels * 4 + 2)
  -- Asking for the size before would keep the old arena, and copy it.
  let c := s.arena.size - kept.size
  return { s with toValues := s.toValues.assign first c back }

/-! ## Housekeeping -/

/-- Forget half of the learned clauses with many levels. Those with at most two stay, and so do those
that the trail needs. -/
partial def reduce (s : Solver) : Solver := Id.run do
  let mut arena := s.arena
  -- A clause that made something true is kept. The lowest bit of its score says so for now.
  for l in s.trail do
    let used := Cause.clause s.cause[l / 2]!
    if used > s.learned then arena := arena.modify (used - 2) (· ||| 1)
  let mut scores := #[]
  let mut c := s.learned + 3
  while c < arena.size do
    let score := arena[c - 2]!
    let size := arena[c - 1]!
    let levels := score / 4
    if score &&& 1 == 0 && levels > 2 && size > 2 then
      if levels ≤ 6 && score &&& 2 != 0 then arena := arena.set! (c - 2) (score - 2)
      else scores := scores.push (levels * 65536 + min size 65535)
    c := c + size + 3
  scores := scores.qsort (· < ·)
  let limit := scores.getD (scores.size / 2) 0
  -- Move the others down. The place of the number in the log says where to.
  let mut to := s.learned + 3
  let mut moved := s.arena.extract 0 s.learned
  c := s.learned + 3
  while c < arena.size do
    let score := arena[c - 2]!
    let size := arena[c - 1]!
    let levels := score / 4
    let isKept := score &&& 1 == 1 || levels ≤ 2 || size ≤ 2 || (levels ≤ 6 && score &&& 2 != 0) ||
      levels * 65536 + min size 65535 < limit
    if isKept then
      moved := ((moved.push arena[c - 3]!).push (score - (score &&& 1))).push size
      for i in [c:c + size] do moved := moved.push arena[i]!
      arena := arena.set! (c - 3) to
      to := to + size + 3
    else arena := arena.set! (c - 3) 0
    c := c + size + 3
  let mut cause := s.cause
  for l in s.trail do
    let old := cause[l / 2]!
    let used := Cause.clause old
    if used > s.learned then
      cause := cause.set! (l / 2) (Cause.make arena[used - 3]! (Cause.level old))
  let mut watches := s.watches
  for l in [0:watches.size] do
    let list := watches[l]!
    watches := watches.set! l #[]
    watches := watches.set! l (renumber s.learned arena list 0 0)
  let reductions := s.reductions + 1
  return { s with
    arena := moved, cause, watches, reductions
    reduceAt := s.conflicts + 2000 + 300 * reductions }
where
  renumber (learned : Nat) (arena list : Array Nat) (i j : Nat) : Array Nat :=
    if i < list.size then
      let w := list[i]!
      let c := Watch.clause w
      if c < learned then renumber learned arena (list.set! j w) (i + 1) (j + 1)
      else
        let to := arena[c - 3]!
        if to == 0 then renumber learned arena list (i + 1) j
        else
          let w := Watch.make to (Watch.other w) (Watch.isPair w)
          renumber learned arena (list.set! j w) (i + 1) (j + 1)
    else list.shrink j

/-- The sequence `1, 1, 2, 1, 1, 2, 4, …`. -/
partial def lubyAt (i : Nat) : Nat := go 1 1
where
  go (size power : Nat) : Nat :=
    if size < i + 1 then go (2 * size + 1) (2 * power)
    else if size == i + 1 then power
    else lubyAt (i - (size - 1) / 2)

/-- A variable without a value, and the one with the most activity among them. -/
partial def choose (order : Heap) (value : ByteArray) : Option Nat × Heap :=
  match order.pop with
  | (none, order) => (none, order)
  | (some v, order) => if value.get! (2 * v) == 0 then (some v, order) else choose order value

/-- Start again, but keep the levels whose decisions would be the same, because they come before any
variable without a value. -/
def restart (s : Solver) : Solver := Id.run do
  let luby := s.luby + (if s.steady then 1 else 0)
  let restartAt := s.conflicts + (if s.steady then 1024 * lubyAt luby else 2)
  let { order, .. } := s
  let s := { s with luby, restartAt, restarts := s.restarts + 1, order := .ofSize 0 }
  if s.steady then
    match choose order s.value with
    | (none, order) => return { s with order }
    | (some next, order) =>
      let score := order.score.get! next
      let order := order.insert next
      let mut kept := min s.leading s.current
      while kept < s.current && order.score.get! (s.trail[s.starts[kept]!]! / 2) > score do
        kept := kept + 1
      return { s with order }.backTo kept
  else
    let s := { s with order }
    let some next := Queue.find s.queue.before s.value s.queue.last | return s
    let time := s.queue.time[next]!
    let mut kept := min s.leading s.current
    while kept < s.current && s.queue.time[s.trail[s.starts[kept]!]! / 2]! > time do kept := kept + 1
    return s.backTo kept

def changeMode (s : Solver) : Solver :=
  let modes := s.modes + 1
  let half := modes / 2 + 1
  { s with
    modes, steady := !s.steady, luby := 0
    modeAt := s.conflicts + 1000 * half * half
    restartAt := s.conflicts + (if s.steady then 2 else 1024) }

/-- Forget the values of the variables of these literals. -/
def forget (target : ByteArray) (trail : Array Nat) : ByteArray :=
  trail.foldl (init := target) fun target l => target.set! (l / 2) noPhase

/-- Change the phases, now and then, so that the search does not stay in one place. -/
def rephase (s : Solver) : Solver := Id.run do
  let s := s.backTo 0
  let n := s.phase.size
  let k := s.rephases % 6
  let mut phase := s.phase
  let mut random := s.random
  for v in [0:n] do
    let bit : UInt8 := match k with
      | 0 => 1
      | 1 | 3 | 5 => if s.target.get! v == noPhase then phase.get! v else s.target.get! v
      | 2 => 0
      | _ => if random / 65536 % 2 == 0 then 0 else 1
    random := (random * 1103515245 + 12345) &&& 4294967295
    phase := phase.set! v bit
  let rephases := s.rephases + 1
  let { target, best, .. } := s
  let s := { s with target := .empty, best := #[] }
  return { s with
    phase, random, rephases, target := forget target best
    rephaseAt := s.conflicts + 1000 * (rephases + 1) }

/-- Remember the values of the trail, if no longer one had no conflict. -/
def aim (s : Solver) (size : Nat) : Solver :=
  if size ≤ s.best.size then s
  else
    let { target, best, .. } := s
    let s := { s with target := .empty, best := #[] }
    let target := forget target best
    let best := s.trail.extract 0 size
    { s with
      best
      target := best.foldl (init := target) fun target l =>
        target.set! (l / 2) (if l &&& 1 == 1 then 1 else 0) }

/-- The first position from `k` on of a literal without a value. -/
partial def nextLead (leads : Array Nat) (value : ByteArray) (k : Nat) : Nat :=
  if h : k < leads.size then
    if value.get! leads[k] == 0 then k else nextLead leads value (k + 1)
  else k

/-- Why a search ends. -/
inductive End where
  /-- It can go on. This is only to tell what it has done. -/
  | paused
  | limit
  /-- All clauses hold. -/
  | model
  | refuted
deriving Inhabited

/-- Search until all clauses hold, they cannot, or the time is over, and pause when learned clauses were forgotten. -/
partial def search (s : Solver) (limit : Nat) : Solver × End :=
  let s := s.propagate
  let s := if s.numbers.isActive && s.conflict == 0 then s.consult else s
  if s.conflict != 0 then
    if s.current == 0 then (s.refute, .refuted)
    else
      let s := if s.steady then s.aim s.starts.back! else s
      search s.learn limit
  else if s.visits > limit then (s, .limit)
  else if s.next < s.trail.size || s.numbers.isOpen then search s limit
  else
    let s := if s.current == 0 && s.explained < s.trail.size then s.explain else s
    if s.conflicts ≥ s.restartAt && (s.steady || s.fast > margin * s.slow) && s.current > 0 then
      search s.restart limit
    else if s.conflicts ≥ s.modeAt then search s.changeMode limit
    else if s.conflicts ≥ s.rephaseAt then search s.rephase limit
    else if s.conflicts ≥ s.reduceAt then (s.reduce, .paused)
    else
      let lead := nextLead s.leads s.value s.lead
      if h : lead < s.leads.size then
        let level := s.current + 1
        let l := s.leads[lead]
        search { s with
          starts := s.starts.push s.trail.size, decisions := s.decisions + 1, lead := lead + 1, leading := level
          toValues := s.toValues.assign l 0 level } limit
      else
      let s := { s with lead }
      let decide (s : Solver) (v : Nat) : Solver :=
        let phase := match if s.numbers.isActive then s.numbers.phase v else none with
          | some holds => if holds then 0 else 1
          | none =>
            let aimed := if s.steady then s.target.get! v else noPhase
            if aimed == noPhase then s.phase.get! v else aimed
        let level := s.current + 1
        { s with
          starts := s.starts.push s.trail.size, decisions := s.decisions + 1
          toValues := s.toValues.assign (2 * v + phase.toNat) 0 level }
      if s.steady then
        let { order, .. } := s
        let s := { s with order := .ofSize 0 }
        match choose order s.value with
        | (none, order) => ({ s with order }, .model)
        | (some v, order) => search (decide { s with order } v) limit
      else match Queue.find s.queue.before s.value s.queue.last with
        | none => (s, .model)
        | some v => search (decide { s with queue := { s.queue with last := v } } v) limit

/-- The numbers for the statistics, from the start of the search on. -/
def totals (s : Solver) : List (String × Nat) :=
  [("conflicts", s.conflicts), ("decisions", s.decisions),
   ("propagations", s.undone + s.trail.size - s.decisions), ("restarts", s.restarts),
   ("pivots", s.numbers.bounds.simplex.pivots), ("steps", s.visits)]

end Solver

/-- Search for a model of the clauses that are left after they were simplified. The variables in
`needed` get a value even if no clause has them. -/
def Solver.start (vars : Nat) (simplifier : Simplifier) (needed : Array Nat) : Solver := Id.run do
  let zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
  let ones (n : Nat) : ByteArray := ⟨Array.replicate n 1⟩
  let (clauses, ids) := simplifier.rest
  let mut occurs := zeros vars
  for c in clauses do for l in c do occurs := occurs.set! (l / 2) 1
  for v in needed do
    let known : UInt8 := simplifier.value.get! (2 * v)
    if known == 0 then occurs := occurs.set! v 1
  -- Gates have greater numbers than their inputs. Among variables that no conflict has used, the inputs
  -- come first, because their values decide those of the others.
  let mut order := { Heap.ofSize vars with
    score := vars.fold (init := .empty) fun v _ score => score.push ((vars - v).toFloat * 1e-9) }
  for v in [0:vars] do if occurs.get! v == 1 then order := order.insert v
  let mut s : Solver := {
    value := zeros (2 * vars), watches := Array.replicate (2 * vars) #[], arena := #[]
    cause := Array.replicate vars 0, place := Array.replicate vars 0, log := simplifier.log, order
    queue := .ofOccurring occurs
    phase := ones vars, target := ⟨Array.replicate vars noPhase⟩, marks := zeros vars
    stamps := Array.replicate (vars + 2) 0, units := simplifier.units }
  for i in [0:clauses.size] do s := s.attach clauses[i]! ids[i]! 0
  -- No clause has a variable whose value is known.
  for l in simplifier.trail do s := { s with toValues := s.toValues.assign l 0 0 }
  return { s with learned := s.arena.size, explained := s.trail.size, next := s.trail.size }

/-! ## More clauses after a model -/

/-- What a search has found out. -/
inductive Outcome where
  /-- It can go on. -/
  | paused
  | unknown
  /-- For each literal, `yes` if it is true. -/
  | model (value : ByteArray)
  | refuted
deriving Inhabited

/-- A search that can go on with more clauses. -/
structure Session where
  solver : Solver
  /-- What the simplifier has kept about variables that are gone. -/
  removed : Array (Option (Nat × Array (Array Nat)))
  kept : Array (Array (Array Nat × Nat))
  /-- For each variable that is gone, its position in `removed` plus one, or `0`. -/
  goneAt : Array Nat
  isRefuted : Bool
deriving Inhabited

namespace Session

/-- `isOpen` says that there can be more clauses later. -/
def start (vars : Nat) (clauses : Array (Array Nat)) (limit : Nat) (isOpen : Bool)
    (numbers : Numbers := {}) : Session :=
  let frozen := if numbers.isActive then
      numbers.variables.foldl (init := ⟨Array.replicate vars 0⟩) fun f v => f.set! v 1
    else .empty
  let simplifier := Simplifier.run vars clauses (limit / 4) isOpen frozen
  let { removed, kept, refuted, log, .. } := simplifier
  if refuted then
    { solver := { (default : Solver) with log }, removed := #[], kept := #[], goneAt := #[]
      isRefuted := true }
  else
    let goneAt := if isOpen then
        removed.size.fold (init := Array.replicate vars 0) fun k _ goneAt =>
          match removed[k]! with
          | some (l, _) => goneAt.set! (l / 2) (k + 1)
          | none => goneAt
      else #[]
    -- Without numbers, the search starts in the steady mode, because that finds models sooner. With numbers,
    -- it is often the other mode that finds the few clauses about them that a refutation needs.
    { solver := { Solver.start vars simplifier numbers.conditions with
        numbers, steady := !numbers.isActive, restartAt := if numbers.isActive then 2 else 1024 }
      removed, kept, goneAt, isRefuted := false }

def search (s : Session) (limit : Nat) : Session × Outcome :=
  if s.isRefuted then (s, .refuted)
  else
    let { solver, removed, kept, goneAt, isRefuted } := s
    match solver.search limit with
    | (solver, .model) =>
      -- The values are chosen within the bounds that hold now.
      let { numbers, .. } := solver
      let solver := { solver with numbers := {} }
      let numbers := if numbers.isActive then numbers.settle else numbers
      let value := complete removed (numbers.decideRest solver.value)
      let solver := { solver with numbers }
      ({ solver, removed, kept, goneAt, isRefuted }, .model value)
    | (solver, .refuted) => ({ solver, removed, kept, goneAt, isRefuted := true }, .refuted)
    | (solver, .limit) => ({ solver, removed, kept, goneAt, isRefuted }, .unknown)
    | (solver, .paused) => ({ solver, removed, kept, goneAt, isRefuted }, .paused)

/-- Make room for more variables. -/
def extend (s : Session) (more : Nat) : Session :=
  if s.isRefuted || more == 0 then s
  else
    let { solver, removed, kept, goneAt, isRefuted } := s
    let zeros := ByteArray.mk (Array.replicate more 0)
    let ones := ByteArray.mk (Array.replicate more 1)
    { removed, kept, isRefuted, goneAt := goneAt ++ Array.replicate more 0
      solver := { solver with
        value := solver.value ++ zeros ++ zeros
        watches := solver.watches ++ Array.replicate (2 * more) #[]
        cause := solver.cause ++ Array.replicate more 0
        place := solver.place ++ Array.replicate more 0
        order := solver.order.extend more, queue := solver.queue.extend more
        phase := solver.phase ++ ones
        target := solver.target ++ ByteArray.mk (Array.replicate more noPhase)
        marks := solver.marks ++ zeros, stamps := solver.stamps ++ Array.replicate more 0
        units := solver.units ++ Array.replicate more 0 } }

/-- Add clauses that have a number in the log, at level `0`. A variable that is gone comes back with
all clauses that it had. -/
private partial def addAll (s : Session) (waiting : Array (Array Nat × Nat)) : Session :=
  if s.isRefuted || waiting.isEmpty then s
  else Id.run do
    let (c, id) := waiting.back!
    let mut waiting := waiting.pop
    let { solver, removed, kept, goneAt, isRefuted } := s
    let mut (solver, removed, kept, goneAt) := (solver, removed, kept, goneAt)
    if c.any fun l => solver.value.get! l == yes then
      return addAll { solver, removed, kept, goneAt, isRefuted } waiting
    let mut left := #[]
    let mut hints := #[]
    for l in c do
      let v := l / 2
      if solver.value.get! l == no then hints := hints.push solver.units[v]!
      else
        left := left.push l
        let k := goneAt[v]!
        if k != 0 then
          waiting := waiting ++ kept[k - 1]!
          kept := kept.set! (k - 1) #[]
          removed := removed.set! (k - 1) none
          goneAt := goneAt.set! v 0
        let { order, queue, .. } := solver
        solver := { solver with order := .ofSize 0, queue := default }
        let queue := if queue.contains v then queue else queue.insert v
        solver := { solver with order := order.insert v, queue }
    let mut id := id
    if !hints.isEmpty then
      let (log, shorter) := solver.log.add left (hints.push id)
      solver := { solver with log }
      id := shorter
    if left.isEmpty then
      -- The clause itself may have been empty.
      if hints.isEmpty then solver := { solver with log := (solver.log.add #[] #[id]).1 }
      return { solver, removed, kept, goneAt, isRefuted := true }
    if left.size == 1 then
      let l := left[0]!
      solver := { solver with
        toValues := solver.toValues.assign l 0 0, units := solver.units.set! (l / 2) id }
    -- With this score, it is never forgotten.
    else solver := solver.attach left id 4
    return addAll { solver, removed, kept, goneAt, isRefuted } waiting

/-- Go on with more clauses. -/
def add (s : Session) (clauses : Array (Array Nat)) : Session := Id.run do
  if s.isRefuted then return s
  let mut s := { s with solver := s.solver.backTo 0 }
  for c in clauses do
    if s.isRefuted then return s
    if let some d := Simplifier.normalize c then
      let { solver, removed, kept, goneAt, isRefuted } := s
      let (log, id) := solver.log.add c #[]
      let (log, id) := if d.size == c.size then (log, id) else log.add d #[id]
      s := addAll { solver := { solver with log }, removed, kept, goneAt, isRefuted } #[(d, id)]
  return s

/-- Take the numbers out of the search after a model, with their values, and at level `0`, so that they
can be extended. -/
def takeNumbers (s : Session) : Numbers × Session :=
  let { solver, removed, kept, goneAt, isRefuted } := s
  let solver := if isRefuted then solver else solver.backTo 0
  let { numbers, .. } := solver
  (numbers, { solver := { solver with numbers := {} }, removed, kept, goneAt, isRefuted })

/-- Put them back, with new variables that the search gives a value to, and literals to decide first. -/
def putNumbers (s : Session) (numbers : Numbers) (first : Nat) (leads : Array Nat) : Session := Id.run do
  if s.isRefuted then return { s with solver := { s.solver with numbers } }
  let { solver, removed, kept, goneAt, isRefuted } := s
  let mut { order, queue, .. } := solver
  let mut solver := { solver with order := .ofSize 0, queue := default }
  for v in numbers.variables first do
    let known : UInt8 := solver.value.get! (2 * v)
    if known == 0 then
      order := order.insert v
      if !queue.contains v then queue := queue.insert v
  return { removed, kept, goneAt, isRefuted
           solver := { solver with order, queue, numbers, leads := solver.leads ++ leads, lead := 0 } }

end Session

end Eremos.Circuit
