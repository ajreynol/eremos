import Eremos.Circuit.Log
import Eremos.Cover.Heap

/-!
# Fewer clauses before the search

A gate has a variable, but the search rarely needs all of them. This replaces the clauses with a
variable by the resolvents on it, if there are not more of them, and drops clauses that others imply.
Like the search, it writes down why each new clause holds, and nothing here is proven.

A model of the remaining clauses says nothing about a variable that is gone. `complete`
gives it a value.
-/

namespace Eremos.Circuit

open Cover (Heap)

structure Simplifier where
  /-- The clauses. One that is gone is empty. -/
  clauses : Array (Array Nat) := #[]
  /-- Their numbers in the log. -/
  ids : Array Nat := #[]
  /-- For each clause, some bits that say which variables it can have. -/
  masks : Array Nat := #[]
  /-- For each literal, the clauses that have it, and maybe some that are gone or had it. -/
  occurs : Array (Array Nat)
  /-- For each literal, how many clauses have it. -/
  counts : Array Nat
  /-- For each literal, `1` if it is true, and `2` if it is false. -/
  value : ByteArray
  /-- For each variable with a value, the number in the log of the clause that says so. -/
  units : Array Nat
  /-- Literals that are true. The first `next` of them have been used. -/
  trail : Array Nat := #[]
  next : Nat := 0
  log : Log
  /-- For each variable that is gone, one of its literals, and the clauses that had it. `none` for a
  variable that came back. -/
  removed : Array (Option (Nat × Array (Array Nat))) := #[]
  /-- Whether there can be more clauses later. Then those of the variables that are gone are kept. -/
  isOpen : Bool := false
  /-- For the entries of `removed`, all clauses that had the variable, with their numbers. -/
  kept : Array (Array (Array Nat × Nat)) := #[]
  /-- For each variable, `1` if it has to stay. -/
  frozen : ByteArray := .empty
  /-- Clauses that may imply others. -/
  agenda : Array Nat := #[]
  isWaiting : ByteArray := .empty
  /-- Marks for literals. They are zero between two steps. -/
  marks : ByteArray
  order : Heap
  refuted : Bool := false
  /-- How many literals were looked at. -/
  visits : Nat := 0
deriving Inhabited

namespace Simplifier

def maskOf (c : Array Nat) : Nat := c.foldl (init := 0) fun m l => m ||| bit (l / 2 % 60)
where
  bit (k : Nat) : Nat := table[k]!
  table : Array Nat := (Array.range 60).map (2 ^ ·)

@[inline] def isGone (s : Simplifier) (i : Nat) : Bool := s.clauses[i]!.isEmpty

/-- Say that a literal is true. -/
def assign (s : Simplifier) (l id : Nat) : Simplifier :=
  match s.value.get! l with
  | 0 => { s with
      value := (s.value.set! l 1).set! (l ^^^ 1) 2
      units := s.units.set! (l / 2) id, trail := s.trail.push l }
  | 1 => s
  | _ =>
    let hints := #[s.units[l / 2]!, id]
    { s with refuted := true, log := (s.log.add #[] hints).1 }

def wait (s : Simplifier) (i : Nat) : Simplifier :=
  if s.isWaiting.get! i == 1 then s
  else { s with agenda := s.agenda.push i, isWaiting := s.isWaiting.set! i 1 }

/-- Add a clause that has a number in the log. -/
def add (s : Simplifier) (c : Array Nat) (id : Nat) : Simplifier :=
  if c.size == 1 then s.assign c[0]! id
  else if c.isEmpty then { s with refuted := true }
  else
    let i := s.clauses.size
    { s with
      clauses := s.clauses.push c, ids := s.ids.push id, masks := s.masks.push (maskOf c)
      occurs := c.foldl (init := s.occurs) fun o l => o.modify l (·.push i)
      counts := c.foldl (init := s.counts) fun n l => n.modify l (· + 1)
      isWaiting := s.isWaiting.push 1, agenda := s.agenda.push i }

def remove (s : Simplifier) (i : Nat) : Simplifier :=
  let c := s.clauses[i]!
  { s with
    clauses := s.clauses.set! i #[]
    counts := c.foldl (init := s.counts) fun n l => n.modify l (· - 1) }

/-- About how many clauses the elimination of a variable gives. -/
def cost (s : Simplifier) (v : Nat) : Nat := s.counts[2 * v]! * s.counts[2 * v + 1]!

/-- Put a variable in the queue, the cheapest first. -/
def enqueue (s : Simplifier) (v : Nat) : Simplifier :=
  if s.value.get! (2 * v) != 0 || s.counts[2 * v]! + s.counts[2 * v + 1]! == 0 then s
  else
    let score := -(s.cost v).toUInt64.toFloat
    if s.order.place[v]! == 0 then
      { s with order := { s.order with score := s.order.score.set! v score }.insert v }
    else if s.order.score.get! v < score then
      let by_ := score - s.order.score.get! v
      { s with order := s.order.bump v by_ }
    else s

/-- Whether a clause is not gone, and has a literal. -/
@[inline] def has (s : Simplifier) (i l : Nat) : Bool := s.clauses[i]!.contains l

/-- Remove a literal from a clause, because the clause with the number `hint` says so. The clause stays in
the list for the literal, since it can be long. -/
def strengthen (s : Simplifier) (i l hint : Nat) : Simplifier :=
  let c := s.clauses[i]!.filter (· != l)
  let id := s.ids[i]!
  let (log, id) := s.log.add c #[hint, id]
  let s := { s with log }
  if c.size ≤ 1 then ({ s with }.remove i).add c id
  else
    let s := { s with
      clauses := s.clauses.set! i c, ids := s.ids.set! i id, masks := s.masks.set! i (maskOf c)
      counts := s.counts.modify l (· - 1) }
    (s.enqueue (l / 2)).wait i

/-- Use the literals that are true. -/
partial def propagate (s : Simplifier) : Simplifier := Id.run do
  let mut s := s
  while s.next < s.trail.size && !s.refuted do
    let l := s.trail[s.next]!
    let id := s.units[l / 2]!
    s := { s with next := s.next + 1 }
    for i in s.occurs[l]! do if s.has i l then s := s.remove i
    for i in s.occurs[l ^^^ 1]! do
      if !s.refuted && s.has i (l ^^^ 1) then s := s.strengthen i (l ^^^ 1) id
    s := { s with occurs := (s.occurs.set! l #[]).set! (l ^^^ 1) #[] }
  return s

/-! ## Clauses that others imply -/

/-- How many literals from `k` on have a mark, plus `1000000` times how many have a negation with
one, and the last such literal. -/
partial def compare (marks : ByteArray) (c : Array Nat) (k same : Nat) (flipped : Nat) : Nat × Nat :=
  if h : k < c.size then
    let l := c[k]
    if marks.get! l == 1 then compare marks c (k + 1) (same + 1) flipped
    else if marks.get! (l ^^^ 1) == 1 then compare marks c (k + 1) (same + 1000000) l
    else compare marks c (k + 1) same flipped
  else (same, flipped)

/-- Remove the clauses that the clause `i` implies, and literals that it makes superfluous. -/
def subsume (s : Simplifier) (i : Nat) : Simplifier := Id.run do
  let c := s.clauses[i]!
  if c.isEmpty then return s
  let id := s.ids[i]!
  let mask := s.masks[i]!
  -- Look through the clauses with the variable that is rarest.
  let mut best := c[0]!
  let mut least := s.occurs[best]!.size + s.occurs[best ^^^ 1]!.size
  for l in c do
    let n := s.occurs[l]!.size + s.occurs[l ^^^ 1]!.size
    if n < least then
      best := l
      least := n
  if least > 1000 then return s
  let mut s := s
  for l in c do s := { s with marks := s.marks.set! l 1 }
  for list in [s.occurs[best]!, s.occurs[best ^^^ 1]!] do
    for j in list do
      let size := s.clauses[j]!.size
      if j != i && size ≥ c.size && mask &&& s.masks[j]! == mask then
        let (same, flipped) := compare s.marks s.clauses[j]! 0 0 0
        s := { s with visits := s.visits + size + 1 }
        if same == c.size then s := s.remove j
        else if same == c.size - 1 + 1000000 && !s.refuted then s := s.strengthen j flipped id
      else s := { s with visits := s.visits + 1 }
  for l in c do s := { s with marks := s.marks.set! l 0 }
  return s

partial def subsumeAll (s : Simplifier) (limit : Nat) : Simplifier :=
  if s.refuted || s.visits > limit then s
  else if s.next < s.trail.size then s.propagate.subsumeAll limit
  else if s.agenda.isEmpty then s
  else
    let i := s.agenda.back!
    let s := { s with agenda := s.agenda.pop, isWaiting := s.isWaiting.set! i 0 }
    (s.subsume i).subsumeAll limit

/-! ## Variables without which it goes -/

/-- How many of the clauses have this size. -/
def countSize (s : Simplifier) (list : Array Nat) (size : Nat) : Nat :=
  list.foldl (init := 0) fun n i => if s.clauses[i]!.size == size then n + 1 else n

/-- Clauses that say that `l` is a conjunction: one that has `l`, and pairs with its negation. -/
def conjunction (s : Simplifier) (l : Nat) (positive negative : Array Nat) :
    Option (Array Nat × Array Nat) × Simplifier := Id.run do
  let count := s.countSize negative 2
  if count == 0 || !positive.any fun i => s.clauses[i]!.size ≤ count + 1 then return (none, s)
  let mut s := s
  let mut implied := #[]
  for j in negative do
    let d := s.clauses[j]!
    if d.size == 2 then
      let m := if d[0]! == l ^^^ 1 then d[1]! else d[0]!
      implied := implied.push (m, j)
      s := { s with marks := s.marks.set! (m ^^^ 1) 1 }
  let mut found := none
  for i in positive do
    let c := s.clauses[i]!
    if found.isNone && c.all fun m => m == l || s.marks.get! m == 1 then
      found := some (#[i], implied.filterMap fun (m, j) =>
        if c.contains (m ^^^ 1) then some j else none)
  for (m, _) in implied do s := { s with marks := s.marks.set! (m ^^^ 1) 0 }
  return (found, s)

/-- Two literals as a number. -/
@[inline] private def pair (a b : Nat) : Nat := if a < b then a * 1073741824 + b else b * 1073741824 + a

/-- For each clause with `l` and two other literals, these as a number, and the clause. -/
private def pairs (s : Simplifier) (l : Nat) (list : Array Nat) : Array Nat × Array Nat := Id.run do
  let mut keys := #[]
  let mut ids := #[]
  for i in list do
    let c := s.clauses[i]!
    if c.size == 3 then
      let (x, y, z) := (c[0]!, c[1]!, c[2]!)
      keys := keys.push (if x == l then pair y z else if y == l then pair x z else pair x y)
      ids := ids.push i
  return (keys, ids)

/-- Clauses that say that `l` is a choice between two literals. -/
def choice (s : Simplifier) (l : Nat) (positive negative : Array Nat) :
    Option (Array Nat × Array Nat) := Id.run do
  if s.countSize positive 3 < 2 || s.countSize negative 3 < 2 then return none
  let (ps, is) := s.pairs l positive
  let (ns, js) := s.pairs (l ^^^ 1) negative
  for x in [0:ps.size] do
    let (a, b) := (ps[x]! >>> 30, ps[x]! &&& 0x3fffffff)
    for (c, t) in [(a, b), (b, a)] do
      -- If `c` is false, `l` or `t` holds. Another clause says the same of the other case.
      if let some j := ns.idxOf? (pair c (t ^^^ 1)) then
        for y in [x + 1:ps.size] do
          let (a', b') := (ps[y]! >>> 30, ps[y]! &&& 0x3fffffff)
          if a' == c ^^^ 1 || b' == c ^^^ 1 then
            let e := if a' == c ^^^ 1 then b' else a'
            if let some k := ns.idxOf? (pair (c ^^^ 1) (e ^^^ 1)) then
              return some (#[is[x]!, is[y]!], #[js[j]!, js[k]!])
  return none

/-- Clauses that say that `l` is an exclusive disjunction of three or four literals. -/
def parity (s : Simplifier) (positive negative : Array Nat) : Option (Array Nat × Array Nat) :=
  Id.run do
  let isPossible (size : Nat) : Bool :=
    let half := 2 ^ (size - 2)
    positive.size ≥ half && negative.size ≥ half &&
      s.countSize positive size ≥ half && s.countSize negative size ≥ half
  let (four, five) := (isPossible 4, isPossible 5)
  if !four && !five then return none
  for i in positive do
    let c := s.clauses[i]!
    if c.size == 4 && four || c.size == 5 && five then
      let vars := (c.map (· / 2)).qsort (· < ·)
      let isOdd (c : Array Nat) : Bool := (c.foldl (· + ·) 0) % 2 == 1
      let same (list : Array Nat) : Array Nat := Id.run do
        let mut all := #[]
        let mut signs := #[]
        for j in list do
          let d := s.clauses[j]!
          if d.size == c.size && isOdd d == isOdd c && s.masks[j]! == s.masks[i]! then
            let sorted := d.qsort (· < ·)
            if sorted.map (· / 2) == vars && !signs.contains sorted then
              all := all.push j
              signs := signs.push sorted
        return all
      let half := 2 ^ (c.size - 2)
      let ps := same positive
      if ps.size == half then
        let ns := same negative
        if ns.size == half then return some (ps, ns)
  return none

/-- Clauses among those of a variable that define it as a gate. Then the resolvents of two others
follow from the resolvents with these. -/
def gate (s : Simplifier) (l : Nat) (positive negative : Array Nat) :
    Option (Array Nat × Array Nat) × Simplifier :=
  -- All resolvents of a single clause are with one of the definition.
  if positive.size == 1 || negative.size == 1 then (none, s) else
  match s.conjunction l positive negative with
  | (some g, s) => (some g, s)
  | (none, s) => match s.conjunction (l ^^^ 1) negative positive with
    | (some (ns, ps), s) => (some (ps, ns), s)
    | (none, s) => match s.choice l positive negative with
      | some g => (some g, s)
      | none => (s.parity positive negative, s)

/-- Whether the resolvent of the clause whose literals have marks and `d` always holds. -/
@[specialize] partial def isTrivial (marks : ByteArray) (d : Array Nat) (l : Nat) (k : Nat) : Bool :=
  if h : k < d.size then
    let m := d[k]
    marks.get! (m ^^^ 1) == 1 && m != l ^^^ 1 || isTrivial marks d l (k + 1)
  else false

/-- The resolvents of clauses with `l` and others with its negation, each with the numbers of both.
`none` if there are more than `limit`. -/
def resolvents (s : Simplifier) (l : Nat) (positive negative : Array Nat) (limit : Nat) :
    Option (Array (Array Nat × Nat × Nat)) × Simplifier := Id.run do
  let (gate, s) := s.gate l positive negative
  let mut s := s
  let mut marks := s.marks
  s := { s with marks := .empty }
  -- The pairs of clauses first: most variables stay, and then this is all there is to do.
  let mut pairs := #[]
  for i in positive do
    let c := s.clauses[i]!
    let isGate := gate.any fun (ps, _) => ps.contains i
    for m in c do marks := marks.set! m 1
    let mut isTooMuch := false
    let mut visits := s.visits
    for j in negative do
      if gate.any fun (_, ns) => ns.contains j == isGate then continue
      let d := s.clauses[j]!
      visits := visits + d.size
      if !isTrivial marks d l 0 then
        pairs := pairs.push (i, j)
        if pairs.size > limit || c.size + d.size > 100 then
          isTooMuch := true
          break
    for m in c do marks := marks.set! m 0
    s := { s with visits }
    if isTooMuch then return (none, { s with marks })
  let mut all := #[]
  for (i, j) in pairs do
    let c := s.clauses[i]!
    for m in c do marks := marks.set! m 1
    let mut r := Array.mkEmpty (c.size + s.clauses[j]!.size - 2)
    for m in c do if m != l then r := r.push m
    for m in s.clauses[j]! do if m != l ^^^ 1 && marks.get! m == 0 then r := r.push m
    all := all.push (r, s.ids[i]!, s.ids[j]!)
    for m in c do marks := marks.set! m 0
  return (some all, { s with marks })

/-- Eliminate a variable, if that does not add clauses. -/
def eliminate (s : Simplifier) (v : Nat) : Simplifier := Id.run do
  let l := 2 * v
  if s.value.get! l != 0 || (v < s.frozen.size && s.frozen.get! v == 1) then return s
  let positive := s.occurs[l]!.filter fun i => s.has i l
  let negative := s.occurs[l + 1]!.filter fun i => s.has i (l + 1)
  let mut s := { s with occurs := (s.occurs.set! l positive).set! (l + 1) negative }
  if positive.size > 20 && negative.size > 20 || positive.size * negative.size > 30 then return s
  let (all, s') := s.resolvents l positive negative (positive.size + negative.size)
  s := s'
  let some all := all | return s
  -- The clauses with one of the literals are enough to find a value again.
  let (kept, side) := if positive.size ≤ negative.size then (l, positive) else (l + 1, negative)
  s := { s with removed := s.removed.push (some (kept, side.map (s.clauses[·]!))) }
  if s.isOpen then
    let both := (positive ++ negative).map fun i => (s.clauses[i]!, s.ids[i]!)
    s := { s with kept := s.kept.push both }
  let mut touched := #[]
  for i in positive ++ negative do
    let c := s.clauses[i]!
    let mut marks := s.marks
    s := { s with marks := .empty }
    for m in c do
      let m := m - m % 2
      if m != l && marks.get! m == 0 then
        marks := marks.set! m 1
        touched := touched.push m
    s := { s with marks }.remove i
  s := { s with occurs := (s.occurs.set! l #[]).set! (l + 1) #[] }
  for (r, first, second) in all do
    if !s.refuted then
      let (log, id) := s.log.add r #[first, second]
      s := { s with log }.add r id
  for m in touched do s := { s with marks := s.marks.set! m 0 }
  for m in touched do s := s.enqueue (m / 2)
  return s

partial def eliminateAll (s : Simplifier) (limit : Nat) : Simplifier :=
  if s.refuted || s.visits > limit then s
  else if s.next < s.trail.size || !s.agenda.isEmpty then
    -- What new clauses imply makes the next elimination cheaper.
    (s.subsumeAll limit).eliminateAll limit
  else match s.order.pop with
    | (none, order) => { s with order }
    | (some v, order) => ({ s with order }.eliminate v).eliminateAll limit

/-- A clause without the literals that it has twice, or `none` if it always holds. -/
def normalize (c : Array Nat) : Option (Array Nat) :=
  c.foldl (init := some #[]) fun done l => do
    let done ← done
    if done.contains (l ^^^ 1) then none else if done.contains l then done else some (done.push l)

/-- Clauses to simplify. The first of them has the number `1` in the log. Everything after this can
rely on it that no clause has a variable twice. -/
def start (vars : Nat) (clauses : Array (Array Nat)) (isOpen : Bool) (frozen : ByteArray) :
    Simplifier := Id.run do
  let mut s : Simplifier := {
    occurs := Array.replicate (2 * vars) #[], counts := Array.replicate (2 * vars) 0
    value := ⟨Array.replicate (2 * vars) 0⟩, marks := ⟨Array.replicate (2 * vars) 0⟩
    units := Array.replicate vars 0, log := { given := clauses.size }, order := .ofSize vars
    isOpen, frozen }
  let mut id := 0
  for c in clauses do
    id := id + 1
    if !s.refuted then
      if let some d := normalize c then
        if d.size == c.size then s := s.add c id
        else
          let (log, shorter) := s.log.add d #[id]
          s := { s with log }.add d shorter
  return s

def run (vars : Nat) (clauses : Array (Array Nat)) (limit : Nat) (isOpen : Bool := false)
    (frozen : ByteArray := .empty) : Simplifier := Id.run do
  let mut s := (start vars clauses isOpen frozen).subsumeAll limit
  for v in [0:vars] do s := s.enqueue v
  s := (s.eliminateAll limit).subsumeAll limit
  -- What is true must have been used, even if the time is over.
  return s.propagate

/-- The clauses that are left, and their numbers in the log. -/
def rest (s : Simplifier) : Array (Array Nat) × Array Nat := Id.run do
  let mut clauses := #[]
  let mut ids := #[]
  for i in [0:s.clauses.size] do
    let c := s.clauses[i]!
    if !c.isEmpty then
      clauses := clauses.push c
      ids := ids.push s.ids[i]!
  return (clauses, ids)

end Simplifier

/-- The value of each literal, given those in a model of the clauses that are left. -/
def complete (removed : Array (Option (Nat × Array (Array Nat)))) (model : ByteArray) :
    ByteArray := Id.run do
  let mut value := model
  -- A variable can also vanish with its last clause. Then any value will do, but it needs one.
  for v in [0:model.size / 2] do
    if value.get! (2 * v) == 0 then value := (value.set! (2 * v) 2).set! (2 * v + 1) 1
  for back in [0:removed.size] do
    -- The literal is false, unless one of its clauses needs it.
    let some (l, clauses) := removed[removed.size - 1 - back]! | continue
    let isNeeded := clauses.any fun c => c.all fun m => m == l || value.get! m != 1
    let (l, m) := if isNeeded then (l, l ^^^ 1) else (l ^^^ 1, l)
    value := (value.set! l 1).set! m 2
  return value

end Eremos.Circuit
