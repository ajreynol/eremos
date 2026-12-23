import Eremos.Cover.Arithmetic
import Eremos.Cover.Axioms
import Eremos.Cover.Heap
import Eremos.Engine

/-!
# Searching for a model or a refutation

Starts from the cell in which the assertions are true, shrinks it by the rules, and
splits it on a term when nothing more follows. When a cell is refuted, the search
works out which facts were needed, and learns the cover that says they cannot all
hold. That refutes many other cells at the same time.

**The search knows no theory.** It explains a deduction by repeating the rule with
fewer facts, and keeping those without which it no longer follows. So a new operator
needs a rule, and nothing here.

Nothing in this file is proven. Its steps are checked, and so is its model.
-/

namespace Eremos.Cover

/-- One change of a term's domain. -/
structure Entry where
  term : Nat
  /-- The domain before. -/
  old : Dom
  /-- The previous entry for the term plus one, or `0`. -/
  previous : Nat
  /-- Why it was changed, or `none` if it was a guess. -/
  reason : Option Reason
  level : Nat
deriving Inhabited

/-- Facts that cannot all hold. -/
structure Conflict where
  facts : List (Nat × Dom)
  /-- The reason that shows it. -/
  hint : Option Reason := none

structure Context where
  problem : Problem
  sorts : Array (Option Srt)
  /-- The nodes that each node is an argument of. -/
  users : Array (Array Nat)
  /-- The constants that are integers. -/
  numbers : Array Nat
  /-- The constants that are bit-vectors, with their widths. -/
  words : Array (Nat × Nat)
  /-- Bounds further from `0` than this are ignored. Otherwise `x * x < x` would make
  them grow without end. -/
  greatest : Nat
  arithmetic : Arithmetic
  /-- The nodes from here on are not in the original problem. The search does not split
  on them, except for `comparisons`. -/
  added : Nat
  /-- An equality `a = b` with the nodes `a ≤ b` and `b ≤ a`, for each one of numbers. -/
  comparisons : Array (Nat × Nat × Nat)
  /-- Whether there are no products of terms. -/
  linear : Bool

structure Search where
  doms : Array Dom
  /-- The domains at level `0`. -/
  root : Array Dom
  /-- The last entry for each term plus one, or `0`. -/
  last : Array Nat
  trail : Array Entry := #[]
  /-- The length of the trail at the start of each level above `0`. -/
  levels : Array Nat := #[]
  covers : Array (Array (Nat × Dom)) := #[]
  /-- The covers to look at when a term's domain shrinks. -/
  watches : Array (Array Nat)
  /-- Terms whose watched covers have to be looked at. -/
  terms : Array Nat := #[]
  /-- Nodes whose rules have to be applied. -/
  nodes : Array Nat := #[]
  waiting : Array Bool
  /-- How often each term has changed since the last split. -/
  changes : Array Nat
  changed : Array Nat := #[]
  conflict : Option Conflict := none
  heap : Heap
  bump : Float := 1
  /-- The last value of each Boolean. -/
  phase : Array Bool
  /-- The facts that explain a conflict, by the entry that established each. -/
  needed : Array Dom := #[]
  steps : Array Step := #[]
  work : Nat := 0
  conflicts : Nat := 0
  bounds : Bounds

abbrev SearchM := ReaderT Context (StateM Search)

@[inline] def level : SearchM Nat := return (← get).levels.size

@[inline] def dom (t : Nat) : SearchM Dom := return (← get).doms.getD t .any

/-! ## Explaining deductions -/

/-- The domain of a term before entry `i`, and the last entry for it before then plus
one. -/
partial def before (s : Search) (t i : Nat) : Dom × Nat :=
  go (s.doms.getD t .any) s.last[t]!
where
  go (d : Dom) (e : Nat) : Dom × Nat :=
    if e > i then
      let entry := s.trail[e - 1]!
      go entry.old entry.previous
    else (d, e)

/-- The entry plus one that established a fact, among those up to `e`, or `0` if it
held from the start. -/
partial def established (s : Search) (fact : Dom) (e : Nat) : Nat :=
  if e == 0 then 0
  else
    let entry := s.trail[e - 1]!
    if entry.old.subset fact then established s fact entry.previous else e

/-- Facts that suffice for the rule of node `i` to restrict `t` to `target` before
entry `e`. -/
def explainNode (n : Node) (i t : Nat) (target : Dom) (e : Nat) (s : Search) :
    List (Nat × Dom) := Id.run do
  let terms := (i :: n.args).eraseDups
  let mut facts : List (Nat × Nat × Dom) := []
  for u in terms do
    let (d, last) := before s u e
    for fact in d.facts do
      unless (s.root.getD u .any).subset fact do
        facts := (established s fact last, u, fact) :: facts
  let root := terms.map fun u => (u, s.root.getD u .any)
  let suffice (facts : List (Nat × Dom)) : Bool :=
    let doms := root.map fun (u, d) =>
      (u, facts.foldl (fun d (v, fact) => if v == u then d.meet fact else d) d)
    let get (u : Nat) : Dom := (doms.lookup u).getD .any
    let d := (implied get i n).foldl (fun d (v, fact) => if v == t then d.meet fact else d) (get t)
    d.isEmpty || d.subset target
  -- Leave out facts, the latest first. Among facts of one entry, leave out those that are
  -- not of the kind that is to be explained: bounds for bits, and bits for bounds.
  let bitwise := target.bits != {}
  let early (a b : Nat × Nat × Dom) : Bool :=
    a.1 > b.1 || a.1 == b.1 && (bitwise == (a.2.2.bits == {}) || bitwise != (b.2.2.bits == {}))
  let mut kept : List (Nat × Dom) := []
  let mut rest := needed suffice [] ((facts.mergeSort early).map (·.2)) facts.length
  -- Weaken those that are needed, so that what is learned from them says more.
  while !rest.isEmpty do
    match rest with
    | [] => break
    | l :: ls =>
      kept := (l.1, weaken l.2 fun d => suffice ((l.1, d) :: kept ++ ls)) :: kept
      rest := ls
  return kept
where
  /-- Facts among `l` that suffice together with `others`, none of which can be left
  out. It halves the list, so that leaving out many facts takes few tries. -/
  needed (suffice : List (Nat × Dom) → Bool) (others l : List (Nat × Dom)) :
      Nat → List (Nat × Dom)
    | 0 => l
    | n + 1 =>
      if suffice others then []
      else if l.length ≤ 1 then l
      else
        let (a, b) := l.splitAt (l.length / 2)
        let a := needed suffice (others ++ b) a n
        a ++ needed suffice (others ++ a) b n
  /-- The weakest version of a fact that is still good enough, found by doubling the
  distance and then halving it. -/
  weaken (fact : Dom) (good : Dom → Bool) : Dom := Id.run do
    let try? (n : Int) : Option Dom := (fact.relax n).filter good
    let mut best := fact
    let mut n : Int := 0
    let mut distance : Int := 1
    for _ in [0:64] do
      match try? (n + distance) with
      | some d => best := d; n := n + distance; distance := 2 * distance
      | none => break
    while distance > 1 do
      distance := distance / 2
      if let some d := try? (n + distance) then
        best := d
        n := n + distance
    return best

/-- Facts that suffice for a reason to restrict `t` to `target` before entry `e`. -/
def explain (r : Reason) (t : Nat) (target : Dom) (e : Nat) : SearchM (List (Nat × Dom)) := do
  let s ← get
  match r with
  | .node i => return explainNode (← read).problem.nodes[i]! i t target e s
  | .cover j =>
    -- The first member is the one that was implied.
    return s.covers[j]!.toList.tail.map fun (u, d) => (u, (before s u e).1.complement d)
  | .linear _ => return [] -- only used for conflicts

/-! ## Shrinking domains -/

/-- A term that keeps changing between two splits is no longer followed after this
many changes, so that `x < y ∧ y < x` does not run forever. The next split follows it
again. -/
def maxChanges : Option Srt → Nat
  | some (.word w) => 30 + w
  | _ => 30

/-- Look at everything that depends on a term's domain. -/
def notify (ctx : Context) (s : Search) (t : Nat) : Search := Id.run do
  let mut s := { s with terms := s.terms.push t }
  unless s.waiting[t]! do
    s := { s with nodes := s.nodes.push t, waiting := s.waiting.set! t true }
  for u in ctx.users[t]! do
    unless s.waiting[u]! do
      s := { s with nodes := s.nodes.push u, waiting := s.waiting.set! u true }
  return s

/-- Restrict a term to a domain. Returns whether that changed anything. -/
def assign (t : Nat) (d : Dom) (reason : Option Reason) : SearchM Bool := do
  let s ← get
  let old := s.doms.getD t .any
  let new := old.meet d
  if new == old then return false
  if new.isEmpty then
    let facts ← match reason with
      | some r => explain r t .empty s.trail.size
      | none => pure []
    modify fun s => { s with conflict := some { facts, hint := reason } }
    return true
  let ctx ← read
  let sort := ctx.sorts.getD t none
  let new := if sort == some .int then old.clip ctx.greatest new else new
  if new == old then return false
  let lvl := s.levels.size
  modify fun s => Id.run do
    let previous := s.last[t]!
    let mut s := { s with
      trail := s.trail.push { term := t, old, previous, reason, level := lvl }
      last := s.last.set! t (s.trail.size + 1)
      doms := s.doms.set! t new }
    if lvl == 0 then s := { s with root := s.root.set! t new }
    return s
  modify fun s => Id.run do
    let n := s.changes[t]!
    let mut s := { s with changes := s.changes.set! t (n + 1) }
    if n == 0 then s := { s with changed := s.changed.push t }
    if n > maxChanges sort then return s
    return notify ctx s t
  return true

/-- Record a deduction at level `0`, where the checker has to follow. -/
def record (r : Reason) : SearchM Unit := do
  if (← level) == 0 then modify fun s => { s with steps := s.steps.push (.shrink r) }

def visitNode (i : Nat) : SearchM Unit := do
  modify fun s => { s with waiting := s.waiting.set! i false, work := s.work + 1 }
  let facts :=
    let doms := (← get).doms
    implied (doms.getD · .any) i ((← read).problem.nodes[i]!)
  let mut changed := false
  for (t, d) in facts do
    if (← get).conflict.isNone then
      if ← assign t d (some (.node i)) then changed := true
  if changed then record (.node i)

/-- Look at a cover when a term's domain shrinks. Returns whether to keep watching
the term. The first two members of a cover are watched. -/
def visitCover (j t : Nat) : SearchM Bool := do
  let c := (← get).covers[j]!
  if c.size < 2 then return false
  let doms := (← get).doms
  let excluded (l : Nat × Dom) : Bool := (doms.getD l.1 .any).disjoint l.2
  -- Put the excluded member that brought us here second.
  let (c, moved) :=
    if c[1]!.1 == t && excluded c[1]! then (c, false)
    else if c[0]!.1 == t && excluded c[0]! then (c.swapIfInBounds 0 1, true)
    else (#[], false)
  if c.isEmpty then return true
  let first := c[0]!
  if (doms.getD first.1 .any).subset first.2 then
    if moved then modify fun s => { s with covers := s.covers.set! j c }
    return true
  let mut other := 0
  for k in [2:c.size] do
    if !excluded c[k]! then
      other := k
      break
  if other != 0 then
    let u := c[other]!.1
    modify fun s => { s with
      covers := s.covers.set! j (c.swapIfInBounds 1 other)
      watches := s.watches.modify u (·.push j) }
    return false
  if moved then modify fun s => { s with covers := s.covers.set! j c }
  if excluded first then
    modify fun s => { s with conflict := some {
      facts := c.toList.map fun (t, d) => (t, (doms.getD t .any).complement d)
      hint := some (.cover j) } }
    if (← level) == 0 then record (.cover j)
  else if ← assign first.1 first.2 (some (.cover j)) then record (.cover j)
  return true

def visitCovers (t : Nat) : SearchM Unit := do
  let watching := (← get).watches[t]!
  modify fun s => { s with watches := s.watches.set! t #[], work := s.work + watching.size }
  let mut kept := #[]
  for j in watching do
    if (← get).conflict.isSome then kept := kept.push j
    else if ← visitCover j t then kept := kept.push j
  modify fun s => { s with watches := s.watches.modify t (kept ++ ·) }

/-- Apply every rule and cover until nothing changes or there is a conflict. -/
partial def propagate : SearchM Unit := do
  let s ← get
  if s.conflict.isSome then
    modify fun s => { s with
      waiting := s.nodes.foldl (·.set! · false) s.waiting, nodes := #[], terms := #[] }
  else if let some t := s.terms.back? then
    modify fun s => { s with terms := s.terms.pop }
    visitCovers t
    propagate
  else if let some i := s.nodes.back? then
    modify fun s => { s with nodes := s.nodes.pop }
    visitNode i
    propagate

/-! ## Learning -/

def bumpTerm (t : Nat) : SearchM Unit :=
  modify fun s => { s with heap := s.heap.bump t s.bump }

/-- Undo everything above a level. -/
def backtrack (target : Nat) : SearchM Unit := do
  if (← level) ≤ target then return
  let ctx ← read
  modify fun s => Id.run do
    let mut s := s
    let start := s.levels[target]!
    while s.trail.size > start do
      let entry := s.trail.back!
      let t := entry.term
      if ctx.sorts.getD t none == some .bool then
        s := { s with phase := s.phase.set! t ((s.doms.getD t .any).itv.isTrue) }
        if t < ctx.added then s := { s with heap := s.heap.insert t }
      s := { s with
        trail := s.trail.pop
        doms := s.doms.set! t entry.old
        last := s.last.set! t entry.previous }
    return { s with levels := s.levels.take target, bounds := s.bounds.backtrack start }

/-- Add a cover to the search and to the steps. -/
def addCover (c : List (Nat × Dom)) (hints : List Reason) : SearchM Nat := do
  let j := (← get).covers.size
  modify fun s => { s with
    covers := s.covers.push c.toArray, steps := s.steps.push (.learn c hints) }
  if let (t, _) :: (u, _) :: _ := c then
    modify fun s => { s with
      watches := (s.watches.modify t (·.push j)).modify u (·.push j) }
  return j

/-- Learn from a conflict, and go back to where the learned cover implies something.
Returns whether the problem is refuted. -/
def learn (conflict : Conflict) : SearchM Bool := do
  modify fun s => { s with
    conflict := none, conflicts := s.conflicts + 1
    needed := s.needed ++ Array.replicate (s.trail.size - s.needed.size) .any }
  -- Mark the entry that established a fact as needed. Returns the entry's level, or
  -- `0` if that adds nothing.
  let need (t : Nat) (fact : Dom) (e : Nat) : SearchM Nat := do
    let s ← get
    let i := established s fact (before s t e).2
    if i == 0 then return 0
    let level := s.trail[i - 1]!.level
    if level == 0 then return 0
    let new := s.needed[i - 1]! == .any
    modify fun s => { s with needed := s.needed.modify (i - 1) (·.meet fact) }
    bumpTerm t
    return if new then level else 0
  let size := (← get).trail.size
  let mut found : List Nat := []
  for (t, fact) in conflict.facts do found := (← need t fact size) :: found
  let top := found.foldl max 0
  -- Replace the latest needed fact by its explanation, until only one is left at its
  -- level.
  let mut count := found.countP (· == top)
  let mut hints : List Reason := conflict.hint.toList
  let mut i := size
  let mut unique : Option (Nat × Dom) := none
  while top > 0 && unique.isNone && i > 0 do
    i := i - 1
    let s ← get
    let fact := s.needed[i]!
    let entry := s.trail[i]!
    if fact == .any || entry.level != top then continue
    modify fun s => { s with needed := s.needed.set! i .any }
    -- Only the opposite of a single fact is a domain.
    match entry.reason, count == 1 && fact.facts.length == 1 with
    | none, _ | _, true => unique := some (entry.term, fact)
    | some r, _ =>
      hints := r :: hints
      count := count - 1
      for (t, fact) in ← explain r entry.term fact i do
        if (← need t fact i) == top then count := count + 1
  modify fun s => { s with bump := s.bump * 1.05 }
  if (← get).bump > 1e100 then
    modify fun s => { s with bump := s.bump * 1e-100, heap := s.heap.rescale 1e-100 }
  match unique with
  | none =>
    -- The facts hold at level 0.
    let j ← addCover [] hints
    modify fun s => { s with steps := s.steps.push (.shrink (.cover j)) }
    return true
  | some (t, fact) =>
    let mut others : List (Nat × Nat × Dom) := []
    while i > 0 do
      i := i - 1
      let s ← get
      let fact := s.needed[i]!
      if fact != .any then
        let entry := s.trail[i]!
        others := fact.facts.map (entry.level, entry.term, ·) ++ others
        modify fun s => { s with needed := s.needed.set! i .any }
    others := others.mergeSort fun a b => a.1 ≥ b.1
    let root := (← get).root
    let negate (t : Nat) (fact : Dom) : Nat × Dom := (t, (root.getD t .any).complement fact)
    let first := negate t fact
    let c := first :: others.map fun (_, t, fact) => negate t fact
    backtrack ((others.head?.map (·.1)).getD 0)
    let j ← addCover c hints
    let _ ← assign first.1 first.2 (some (.cover j))
    record (.cover j)
    return false

/-! ## Splitting -/

/-- Look again at the terms that were no longer followed. Returns whether there were any. -/
def follow : SearchM Bool := do
  let ctx ← read
  modifyGet fun s => Id.run do
    let mut s := s
    let mut found := false
    for u in s.changed do
      if s.changes[u]! > maxChanges (ctx.sorts.getD u none) + 1 then
        s := notify ctx s u
        found := true
      s := { s with changes := s.changes.set! u 0 }
    return (found, { s with changed := #[] })

/-- Split a cell: assume a fact, and return to its opposite if that is refuted. -/
def guess (t : Nat) (d : Dom) : SearchM Unit := do
  let _ ← follow
  modify fun s => { s with levels := s.levels.push s.trail.size }
  let _ ← assign t d none

/-- The Boolean term with the highest score that has no value yet. -/
partial def nextBoolean : SearchM (Option Nat) := do
  let next ← modifyGet fun s =>
    -- Take the heap out of the state, so that it is updated in place.
    let heap := s.heap
    let s := { s with heap := { score := .empty, place := #[] } }
    match heap.pop with
    | (none, heap) => (none, { s with heap })
    | (some t, heap) => (some (t, (s.doms.getD t .any).point?.isSome), { s with heap })
  match next with
  | none => return none
  | some (t, known) => if known then nextBoolean else return some t

/-- The number in an interval that is closest to `n`. -/
def closest (n : Int) (I : Itv) : Int :=
  let n := match I.lo with
    | some l => max l n
    | none => n
  match I.hi with
  | some h => min h n
  | none => n

/-- The value for a term that the simplex suggests, or else `0`. -/
def suggestion (a : Arithmetic) (s : Search) (t : Nat) : Rat :=
  match a.varOf[t]? with
  | some v => s.bounds.simplex.value.getD v 0
  | none => 0

/-- A model whose constants have values from the cell: those closest to what the simplex
suggests if `suggest`, and else those closest to `0`. Constants of a sort that the
search does not know keep their default. -/
def candidate (p : Problem) (a : Arithmetic) (s : Search) (suggest : Bool) : Model :=
  let start (i : Nat) : Int := if suggest then (suggestion a s i).floor else 0
  Nat.fold p.nodes.size (init := {}) fun i _ m =>
    match p.nodes[i].op with
    | .const x .bool => m.set x (.bool (s.doms.getD i .any).itv.isTrue)
    | .const x .int => m.set x (.int (closest (start i) (s.doms.getD i .any).itv))
    | .const x (.word w) =>
      let d := s.doms.getD i .any
      m.set x (.word w (.ofNat w ((d.bits.leastFrom w (d.itv.lo.getD 0).toNat).getD 0)))
    | _ => m

/-- The most pivots for one cell. -/
def maxPivots : Nat := 2000

/-- Look for a contradiction between the inequalities that the cell implies. -/
def checkLinear : SearchM Unit := do
  let a := (← read).arithmetic
  if a.rows.isEmpty then return
  modify fun s =>
    -- Take the bounds out of the state, so that they are updated in place.
    let bounds := s.bounds
    let s := { s with bounds := default }
    let before := bounds.simplex.work
    let size := s.trail.size
    let seen := bounds.seen
    let bounds := (size - seen).fold (init := bounds) fun i _ bounds =>
      a.users[s.trail[seen + i]!.term]!.foldl (·.visit a s.doms · (seen + i + 1)) bounds
    let (refutation, bounds) := { bounds with seen := size }.check a s.doms maxPivots
    { s with
      work := s.work + (bounds.simplex.work - before), bounds
      conflict := refutation.map fun r => { facts := r.facts, hint := some r.reason } }

/-- A term with a value that is not an integer, and that value. -/
def fractional (a : Arithmetic) (s : Search) : Option (Nat × Rat) :=
  a.termOf.size.fold (init := none) fun v _ found =>
    match found, a.termOf[v] with
    | none, some t => let x := s.bounds.simplex.value.getD v 0; if x.den == 1 then none else some (t, x)
    | _, _ => found

/-- A comparison to split on, because the candidate makes two numbers equal that have to
be different. -/
def violated (ctx : Context) (s : Search) : Option Nat :=
  let values := ctx.problem.values (candidate ctx.problem ctx.arithmetic s true)
  let undecided (t : Nat) : Bool := (s.doms.getD t .any).point?.isNone
  ctx.comparisons.findSome? fun (i, j, k) =>
    match ctx.problem.nodes[i]!.args with
    | [a, b] =>
      if (s.doms.getD i .any).itv.isFalse && values[a]! == values[b]! && undecided j && undecided k
      then some j else none
    | _ => none

/-- Restarts come after 100 times these numbers of conflicts. -/
partial def luby (i : Nat) : Nat :=
  let rec size (k : Nat) : Nat := if 2 ^ k - 1 ≥ i then k else size (k + 1)
  let k := size 1
  if i == 2 ^ k - 1 then 2 ^ (k - 1) else luby (i - (2 ^ (k - 1) - 1))

partial def loop (limit : Nat) (restarts nextRestart : Nat) : SearchM Result := do
  propagate
  if (← get).work > limit then return .unknown "step limit reached"
  if (← get).conflict.isNone then checkLinear
  if let some conflict := (← get).conflict then
    if ← learn conflict then return .unsat
    loop limit restarts nextRestart
  else if (← get).conflicts ≥ nextRestart then
    backtrack 0
    loop limit (restarts + 1) ((← get).conflicts + 100 * luby (restarts + 1))
  else if let some t ← nextBoolean then
    guess t (.bool ((← get).phase[t]!))
    loop limit restarts nextRestart
  else
    let s ← get
    let ctx ← read
    let a := ctx.arithmetic
    -- Every Boolean of the original problem has a value.
    for suggest in if ctx.linear then [true] else [true, false] do
      let m := candidate ctx.problem a s suggest
      modify fun s => { s with work := s.work + ctx.problem.nodes.size }
      if ctx.problem.holds m then return .sat m
    if ctx.linear then
      if let some (t, x) := fractional a s then
        guess t (.num (.atMost x.floor))
        return ← loop limit restarts nextRestart
    if let some t := violated ctx s then
      guess t (.bool s.phase[t]!)
      return ← loop limit restarts nextRestart
    -- Give the numbers values, from the smallest range up.
    let mut best : Option (Nat × Option Nat) := none
    for t in ctx.numbers do
      match (s.doms.getD t .any).itv with
      | ⟨some l, some h⟩ =>
        let width := (h - l).toNat
        if width > 0 && (best.all fun (_, w) => w.all (width < ·)) then best := some (t, some width)
      | _ => if best.isNone then best := some (t, none)
    match best with
    | none =>
      -- Give a bit of a bit-vector a value: the highest one that is not known, of the
      -- constant that was in the most conflicts.
      let mut bit : Option (Nat × Nat) := none
      for (t, w) in ctx.words do
        let b := (s.doms.getD t .any).bits
        let unknown := Bits.diff (Bits.mask w) (b.ones ||| b.zeros)
        if unknown != 0 && bit.all fun (u, _) => s.heap.score.get! u < s.heap.score.get! t then
          bit := some (t, 2 ^ unknown.log2)
      match bit with
      | none =>
        if ← follow then loop limit restarts nextRestart
        else return .unknown "a cell that cannot be split"
      | some (t, b) =>
        guess t (.num .top ⟨0, b⟩)
        loop limit restarts nextRestart
    | some (t, _) =>
      let I := (s.doms.getD t .any).itv
      let v := closest 0 I
      guess t (.num (if I.hi == some v then .atLeast v else .atMost v))
      loop limit restarts nextRestart

/-- Search for a model or a refutation, for which it also returns the steps. The covers
hold in every model, and the nodes from `added` on are not in the original problem. -/
def search (p : Problem) (added : Nat) (covers : Array Cover) (limit : Nat) :
    Result × Array Step :=
  let sorts := p.sorts
  let n := p.nodes.size
  let root := initial p
  let bools := (Array.range added).filter fun t => sorts.getD t none == some .bool
  let linears := p.linears
  let arithmetic := Arithmetic.ofProblem p sorts linears
  let context : Context := {
    problem := p, sorts, arithmetic, added
    comparisons := covers.filterMap fun
      | [(i, _), (j, _), (k, _)] => some (i, j, k)
      | _ => none
    linear := n.all fun i _ => !(p.nodes[i].op == .mul && linears[i]! == .term i)
    users := Nat.fold n (init := Array.replicate n #[]) fun i _ users =>
      p.nodes[i].args.eraseDups.foldl (fun users a => users.modify a (·.push i)) users
    numbers := (Array.range n).filter fun t =>
      p.nodes[t]!.op matches .const _ _ && sorts.getD t none == some .int
    words := (Array.range n).filterMap fun t =>
      match p.nodes[t]!.op with
      | .const _ (.word w) => some (t, w)
      | _ => none
    greatest := 2 ^ 64 * p.nodes.foldl (init := 1) fun n node =>
      match node.op with
      | .int k | .div k | .mod k => max n k.natAbs
      | _ => n }
  let start : Search := {
    doms := root.doms, root := root.doms
    last := Array.replicate n 0
    covers := covers.map (·.toArray)
    watches := Nat.fold covers.size (init := Array.replicate n #[]) fun j _ watches =>
      match covers[j] with
      | (t, _) :: (u, _) :: _ => (watches.modify t (·.push j)).modify u (·.push j)
      | _ => watches
    -- Every cover is looked at once.
    terms := Array.range n
    nodes := Array.range n
    waiting := Array.replicate n true
    changes := Array.replicate n 0
    heap := bools.foldr (fun t h => h.insert t) (Heap.ofSize n)
    phase := Array.replicate n false
    bounds := (arithmetic.bounds.size + arithmetic.bounded.size).fold
      (init := .ofArithmetic arithmetic) fun k _ s => s.visit arithmetic root.doms k 0 }
  if root.empty then (.unsat, #[])
  else
    let run : SearchM Result := do
      for j in [0:covers.size] do
        if let [(t, d)] := covers[j]! then
          if ← assign t d (some (.cover j)) then record (.cover j)
      loop limit 1 100
    let (result, s) := (run.run context).run start
    (result, s.steps)

def engine : Engine where
  name := "cover"
  run p limits :=
    let e := extension p
    let q := extend p e.nodes
    if q.wellFormed then
      let covers := axioms q e.index
      let (result, steps) := search q p.nodes.size covers limits.steps
      match result with
      | .unsat => if check q covers steps then .unsat else .unknown "the refutation was rejected"
      | result => result
    else .unknown "the added terms are not well-formed"

end Eremos.Cover
