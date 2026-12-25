import Eremos.Cover.Simplex

/-!
# Bounds on differences

When every sum that is compared with something is a difference of two variables, there is no need for the
simplex. Each variable gets a *potential*, and a bound `x - y ≤ c` says that the potential of `x` is at
most `c` more than that of `y`. When a bound gets tighter, the potentials of some variables are lowered to
make up for that. If this comes back to where it started, the bounds on the way contradict each other: they
form a cycle, and their sum is negative. The method is that of Cotton and Maler (SAT 2006).

A variable by itself is its difference from a variable that stands for `0`, with the number `0` here. The
variable `v` of the simplex has the number `v + 1`.

Potentials are whole numbers of a *unit*, which is `1` if all variables are integers. They are kept as
floating-point numbers, which are exact as long as they are small, and otherwise the simplex is used. For
real numbers, the unit is so small that `<` can be `≤` with one unit less: a cycle has fewer bounds than
there are units in the smallest positive sum.

Nothing here is proven: what it finds is checked.
-/

namespace Eremos.Cover

structure Differences where
  /-- Whether all rows are differences. -/
  enabled : Bool := true
  /-- For each variable of the simplex, the numbers of the two whose difference it is. -/
  left : Array Nat := #[]
  right : Array Nat := #[]
  /-- For each number, the variables of the simplex that it is in, times two, plus one if it is the first
  one there, and the other number. -/
  edges : Array (Array Nat) := #[#[]]
  /-- The bounds of each variable of the simplex, in units. -/
  lo : FloatArray := .empty
  hi : FloatArray := .empty
  potential : FloatArray := .mk #[0]
  /-- The units that `1` has: a common denominator of all bounds, times `slices`. -/
  denominator : Nat := 1
  slices : Nat := 1
  /-- Bounds that the potentials may violate: the variable times two, plus one for a lower bound. -/
  pending : Array Nat := #[]
  /-- Whether each of these is in `pending`. Such a bound does not count when others are looked at. -/
  waiting : ByteArray := .empty
  /-- For the search: the new potentials, whether there is one (`1`) that is final (`2`), and the bound that
  it is because of. -/
  next : FloatArray := .mk #[0]
  state : ByteArray := .mk #[0]
  because : Array Nat := #[0]
deriving Inhabited

namespace Differences

/-- Sums of a few numbers less than this are exact. -/
@[noinline] def greatestNat : Nat := 2 ^ 50
@[noinline] def greatest : Float := .ofNat greatestNat

@[noinline] def infinite : Float := 1.0 / 0.0

@[inline] def unit (d : Differences) : Nat := d.denominator * d.slices

/-- The bound in units, if that is a small number. -/
def inUnits (d : Differences) (l : Limit) (lower : Bool) : Option Float :=
  let n := l.value.num * (d.unit / l.value.den : Nat)
  let n := if l.strict then if lower then n + 1 else n - 1 else n
  if n.natAbs < greatestNat && d.unit % l.value.den == 0 then some (.ofInt n) else none

/-- Add a variable of the simplex, which is the difference of two others or stands for itself. -/
def add (d : Differences) (ends : Option (Nat × Nat)) : Differences :=
  let v := d.left.size
  let (a, b) := match ends with
    | some (x, y) => (x + 1, y + 1)
    | none => (v + 1, 0)
  let edges := d.edges.push #[]
  { d with
    left := d.left.push a, right := d.right.push b
    edges := (edges.modify a fun e => (e.push (2 * v + 1)).push b).modify b fun e =>
      (e.push (2 * v)).push a
    lo := d.lo.push (-infinite), hi := d.hi.push infinite
    potential := d.potential.push (d.potential.get! 0), next := d.next.push 0, state := d.state.push 0
    because := d.because.push 0, waiting := (d.waiting.push 0).push 0 }

/-- Work out all bounds again, with another unit. The potentials are still right. -/
def rescale (d : Differences) (s : Simplex) (denominator slices : Nat) : Differences := Id.run do
  let factor : Float := .ofNat (denominator * slices / d.unit)
  let mut d := { d with denominator, slices }
  for i in [0:d.potential.size] do
    let x := d.potential.get! i * factor
    if x.abs ≥ greatest then d := { d with enabled := false }
    d := { d with potential := d.potential.set! i x }
  for v in [0:d.lo.size] do
    for lower in [true, false] do
      if let some l := if lower then s.lo[v]! else s.hi[v]! then
        match d.inUnits l lower with
        | some x => d := if lower then { d with lo := d.lo.set! v x } else { d with hi := d.hi.set! v x }
        | none => d := { d with enabled := false }
  return d

/-- Give a variable of the simplex `s` a bound, or none. If `tighter`, the potentials may violate it. -/
def setBound (d : Differences) (s : Simplex) (v : Nat) (lower : Bool) (b : Option Limit)
    (tighter : Bool) : Differences :=
  let d := match b with
    | none => d
    | some b =>
      let denominator := d.denominator.lcm b.value.den
      -- At least as many slices as variables, and more, so that this happens seldom.
      let slices := if (b.strict || d.slices != 1) && d.slices ≤ d.left.size + 1 then
        2 ^ ((d.left.size + 1).log2 + 3) else d.slices
      if denominator == d.denominator && slices == d.slices then d else d.rescale s denominator slices
  let x := match b with
    | none => some (if lower then -infinite else infinite)
    | some b => d.inUnits b lower
  match x with
  | none => { d with enabled := false }
  | some x =>
    let d := if lower then { d with lo := d.lo.set! v x } else { d with hi := d.hi.set! v x }
    let k := if lower then 2 * v + 1 else 2 * v
    if tighter && d.waiting.get! k == 0 then
      { d with pending := d.pending.push k, waiting := d.waiting.set! k 1 }
    else d

/-! ## A queue of numbers with priorities -/

/-- The least priority comes first. -/
structure Order where
  /-- The priorities. It can be longer than `items`, because removing the last number would copy it. -/
  keys : FloatArray := .empty
  items : Array Nat := #[]

namespace Order

private partial def up (o : Order) (i : Nat) (key : Float) (item : Nat) : Order :=
  let parent := (i - 1) / 2
  if i == 0 || o.keys.get! parent ≤ key then
    { keys := o.keys.set! i key, items := o.items.set! i item }
  else
    let (k, x) := (o.keys.get! parent, o.items[parent]!)
    up { keys := o.keys.set! i k, items := o.items.set! i x } parent key item

private partial def down (o : Order) (i : Nat) (key : Float) (item : Nat) : Order :=
  let left := 2 * i + 1
  if left ≥ o.items.size then { keys := o.keys.set! i key, items := o.items.set! i item }
  else
    let child := if left + 1 < o.items.size && o.keys.get! (left + 1) < o.keys.get! left then left + 1
      else left
    let k := o.keys.get! child
    if key ≤ k then { keys := o.keys.set! i key, items := o.items.set! i item }
    else
      let x := o.items[child]!
      down { keys := o.keys.set! i k, items := o.items.set! i x } child key item

def insert (o : Order) (key : Float) (item : Nat) : Order :=
  let n := o.items.size
  let keys := if n < o.keys.size then o.keys else o.keys.push key
  up { keys, items := o.items.push item } n key item

/-- Remove the first item, if there is one. -/
def pop (o : Order) : Order :=
  let n := o.items.size - 1
  let (key, item) := (o.keys.get! n, o.items[n]!)
  let o := { o with items := o.items.pop }
  if n == 0 then o else down o 0 key item

end Order

/-! ## Repairing the potentials -/

inductive Outcome where
  | feasible
  /-- These bounds contradict each other. Each is a variable times two, plus one for a lower bound. -/
  | cycle (bounds : List Nat)
  /-- The numbers are too large. -/
  | tooLarge
deriving Inhabited

/-- The number whose potential is limited by a bound, that of the one that limits it, and by how much it
can be more. -/
@[inline] def limited (d : Differences) (k : Nat) : Nat := if k % 2 == 1 then d.right[k / 2]! else d.left[k / 2]!
@[inline] def limiting (d : Differences) (k : Nat) : Nat := if k % 2 == 1 then d.left[k / 2]! else d.right[k / 2]!
@[inline] def distance (d : Differences) (k : Nat) : Float :=
  if k % 2 == 1 then -(d.lo.get! (k / 2)) else d.hi.get! (k / 2)

/-- Lower the potentials of what is limited by the number `a`, which has a new one. `source` is the number
that the change comes from. Returns whether that would have to change too. -/
partial def relax (d : Differences) (a source : Nat) (edges : Array Nat) (i : Nat) (queue : Order)
    (touched : Array Nat) : Bool × Differences × Order × Array Nat :=
  if h : i + 1 < edges.size then
    -- `a` is the first one in `v` if the lowest bit is set. Then the lower bound limits the other one.
    let k := edges[i]
    let b := edges[i + 1]
    if d.waiting.get! k != 0 || d.state.get! b == 2 then relax d a source edges (i + 2) queue touched
    else
      let x := d.next.get! a + d.distance k
      let old := if d.state.get! b == 0 then d.potential.get! b else d.next.get! b
      if x < old then
        if b == source then (true, { d with because := d.because.set! b k }, queue, touched)
        else
          let touched := if d.state.get! b == 0 then touched.push b else touched
          let d := { d with
            next := d.next.set! b x, state := d.state.set! b 1, because := d.because.set! b k }
          relax d a source edges (i + 2) (queue.insert (x - d.potential.get! b) b) touched
      else relax d a source edges (i + 2) queue touched
  else (false, d, queue, touched)

/-- Go on until every potential is right, or the change comes back to `source`. -/
partial def lower (d : Differences) (source : Nat) (queue : Order) (touched : Array Nat) :
    Bool × Differences × Array Nat :=
  match queue.items[0]? with
  | none => (false, d, touched)
  | some a =>
    let queue := queue.pop
    if d.state.get! a == 2 then lower d source queue touched
    else
      let d := { d with state := d.state.set! a 2 }
      match relax d a source d.edges[a]! 0 queue touched with
      | (true, d, _, touched) => (true, d, touched)
      | (false, d, queue, touched) => lower d source queue touched

/-- The bounds on the way back from the number `a` to `target`. -/
partial def back (d : Differences) (a target : Nat) (found : List Nat) : List Nat :=
  let k := d.because[a]!
  let b := d.limiting k
  if b == target then k :: found else back d b target (k :: found)

/-- Make the potentials right for all bounds. Also returns how many were changed. -/
partial def solve (d : Differences) (work : Nat := 0) : Outcome × Differences × Nat :=
  match d.pending.back? with
  | none => (.feasible, d, work)
  | some k =>
    let done (d : Differences) : Differences :=
      { d with pending := d.pending.pop, waiting := d.waiting.set! k 0 }
    let (a, b) := (d.limiting k, d.limited k)
    let x := d.potential.get! a + d.distance k
    if d.potential.get! b ≤ x then solve (done d) (work + 1)
    else
      let d := { d with
        next := d.next.set! b x, state := d.state.set! b 1, because := d.because.set! b k }
      let (cycle, d, touched) := d.lower a (({} : Order).insert 0 b) #[b]
      let work := work + touched.size
      let clear (d : Differences) : Differences :=
        { d with state := touched.foldl (·.set! · 0) d.state }
      -- The potentials are as before, so the bound still waits.
      if cycle then (.cycle (back d a a []), clear d, work)
      else if touched.any fun b => (d.next.get! b).abs ≥ greatest then
        ({ clear d with enabled := false } |> fun d => (.tooLarge, d, work))
      else
        let potential := touched.foldl (fun p b => p.set! b (d.next.get! b)) d.potential
        solve (done (clear { d with potential })) work

/-- The value of a variable of the simplex, or `0` if it was not added yet. -/
def valueAt (d : Differences) (v : Nat) : Rat :=
  if v ≥ d.left.size then 0 else
  let x := d.potential.get! d.left[v]! - d.potential.get! d.right[v]!
  let n : Int := x.toInt64.toInt
  if d.unit == 1 then n else mkRat n d.unit

end Differences

end Eremos.Cover
