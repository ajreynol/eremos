import Eremos.Engine
import Eremos.Itv

/-!
# An engine that covers the assignments with cells

A *cell* gives every term an interval that its value lies in, and stands for the
assignments under which that is so. Booleans are `0` and `1`.

The search starts from the cell in which the assertions are true. It shrinks the
intervals by what each operator implies about its arguments and its result. If one
becomes empty, the cell is refuted. Otherwise it tries a model from the cell, and
if that fails, it splits the cell in two at some term and searches both halves.
The problem is unsatisfiable if the cells refuted cover the first one.

`verification/EremosProofs/Cells.lean` proves this sound for any choice of where to
split, so `chooseSplit` can be changed freely.

This is the plainest version of the idea. It learns nothing from a refuted cell,
and an interval cannot express a relation between two terms, so it does not refute
`x < y ∧ y < x` when `x` and `y` are unbounded.
-/

namespace Eremos.Cells

structure Cell where
  itvs : Array Itv
  /-- Some interval is empty. -/
  empty : Bool := false
  /-- An interval has shrunk since this was last reset. -/
  changed : Bool := false

namespace Cell

def get (c : Cell) (i : Nat) : Itv := c.itvs.getD i default

/-- Restrict the term with index `i` to `I`. -/
def meet (c : Cell) (i : Nat) (I : Itv) : Cell :=
  let old := c.get i
  let new := old.inter I
  if new = old then c
  else { itvs := c.itvs.setIfInBounds i new, empty := c.empty || new.isEmpty, changed := true }

end Cell

/-- What the node with index `i` implies about its own value and its children's. -/
def implied (get : Nat → Itv) (i : Nat) : Node → List (Nat × Itv)
  | .const _ _ => []
  | .bool b => [(i, .point (if b then 1 else 0))]
  | .int n => [(i, .point n)]
  | .not a => [(i, (Itv.point 1).sub (get a)), (a, (Itv.point 1).sub (get i))]
  | .and a b =>
    let (r, x, y) := (get i, get a, get b)
    if r.isTrue then [(a, .point 1), (b, .point 1)]
    else if x.isFalse || y.isFalse then [(i, .point 0)]
    else if x.isTrue then [(i, y), (b, r)]
    else if y.isTrue then [(i, x), (a, r)]
    else []
  | .or a b =>
    let (r, x, y) := (get i, get a, get b)
    if r.isFalse then [(a, .point 0), (b, .point 0)]
    else if x.isTrue || y.isTrue then [(i, .point 1)]
    else if x.isFalse then [(i, y), (b, r)]
    else if y.isFalse then [(i, x), (a, r)]
    else []
  | .eq a b =>
    let (r, x, y) := (get i, get a, get b)
    if r.isTrue then [(a, y), (b, x)]
    else if (x.inter y).isEmpty then [(i, .point 0)]
    else
      match x.point?, y.point? with
      | some _, some _ => [(i, .point 1)]
      | some n, none => if r.isFalse then [(b, y.without n)] else []
      | none, some n => if r.isFalse then [(a, x.without n)] else []
      | none, none => []
  | .ite c a b =>
    let (r, t, x, y) := (get i, get c, get a, get b)
    if t.isTrue then [(i, x), (a, r)]
    else if t.isFalse then [(i, y), (b, r)]
    else if (r.inter x).isEmpty then [(c, .point 0)]
    else if (r.inter y).isEmpty then [(c, .point 1)]
    else [(i, x.hull y)]
  | .add a b =>
    let (r, x, y) := (get i, get a, get b)
    [(i, x.add y), (a, r.sub y), (b, r.sub x)]
  | .mul a b =>
    let (r, x, y) := (get i, get a, get b)
    (i, if a = b then (x.mul y).inter (.atLeast 0) else x.mul y) ::
      match x.point?, y.point? with
      | some k, _ => if k = 0 then [] else [(b, r.unscale k)]
      | _, some k => if k = 0 then [] else [(a, r.unscale k)]
      | _, _ => []
  | .le a b =>
    let (r, x, y) := (get i, get a, get b)
    if r.isTrue then [(a, ⟨none, y.hi⟩), (b, ⟨x.lo, none⟩)]
    else if r.isFalse then
      [(a, ⟨y.lo.map (· + 1), none⟩), (b, ⟨none, x.hi.map (· - 1)⟩)]
    else if (x.sub y).isFalse then [(i, .point 1)]
    else if (x.sub y).isTrue then [(i, .point 0)]
    else []
  | .div a k => [(i, (get a).div k), (a, ((get i).scale k).add ⟨some 0, some (k.natAbs - 1)⟩)]
  | .mod a k =>
    match (get a).point? with
    | some n => [(i, .point (n % k))]
    | none => [(i, ⟨some 0, some (k.natAbs - 1)⟩)]

/-- Shrink a cell by what one node implies. -/
def visit (p : Problem) (c : Cell) (i : Nat) (h : i < p.nodes.size) : Cell :=
  if c.empty then c
  else (implied c.get i p.nodes[i]).foldl (fun c (j, I) => c.meet j I) c

/-- Shrink a cell by what every node implies, from the assertions down to the
constants and back, until nothing changes or `rounds` runs out. -/
def propagate (p : Problem) : (rounds : Nat) → Cell → Cell
  | 0, c => c
  | rounds + 1, c =>
    let c := { c with changed := false }
    let c := Nat.foldRev p.nodes.size (fun i h c => visit p c i h) c
    let c := Nat.fold p.nodes.size (fun i h c => visit p c i h) c
    if c.empty || !c.changed then c else propagate p rounds c

/-- The cell in which the assertions are true. -/
def initial (p : Problem) : Cell :=
  let itvs := p.sorts.map fun
    | some .bool => ⟨some 0, some 1⟩
    | _ => .top
  p.asserts.foldl (fun c a => c.meet a (.point 1)) { itvs }

/-! ## Heuristics

Nothing is proven about these, and the engine is sound whatever they return. -/

/-- The member of an interval that is closest to `0`. -/
def closestToZero : Itv → Int
  | ⟨some l, some h⟩ => if 0 < l then l else if h < 0 then h else 0
  | ⟨some l, none⟩ => max l 0
  | ⟨none, some h⟩ => min h 0
  | ⟨none, none⟩ => 0

/-- A model whose constants have values from the cell. -/
def candidate (p : Problem) (c : Cell) : Model :=
  Nat.fold p.nodes.size (init := {}) fun i _ m =>
    match p.nodes[i] with
    | .const .bool s => { m with bools := m.bools.insert s (c.get i).isTrue }
    | .const .int s => { m with ints := m.ints.insert s (closestToZero (c.get i)) }
    | _ => m

/-- Whether a Boolean term may still be either `true` or `false`. -/
def undecided (I : Itv) : Bool := !I.isTrue && !I.isFalse

/-- A Boolean argument that must be decided to explain the value of the node. -/
def chooseArgument (get : Nat → Itv) (i : Nat) (srt : Nat → Option Srt) : Node → Option Nat
  | .and a b | .or a b =>
    -- Propagation has settled every case but this one, where one of them must
    -- take the value of the result.
    if undecided (get i) then none
    else if undecided (get a) && undecided (get b) then some a else none
  | .eq a b =>
    if srt a = some .bool && !undecided (get i) && undecided (get a) && undecided (get b)
    then some a else none
  | .ite c _ _ => if undecided (get c) then some c else none
  | _ => none

/-- Where to divide an interval that has more than one member: `(k, k + 1)` means
between `k` and `k + 1`. -/
def splitPoint : Itv → Int
  | ⟨some l, some h⟩ => (l + h) / 2
  | ⟨some l, none⟩ => if l < 0 then 0 else 2 * l + 1
  | ⟨none, some h⟩ => if 0 < h then 0 else 2 * h - 1
  | ⟨none, none⟩ => 0

/-- How to divide a cell in two: the term is at most `point` in one half, and more
than `point` in the other. -/
structure Split where
  term : Nat
  point : Int
  /-- Search the half with the greater values first. -/
  upperFirst : Bool

/-- Bounds beyond this are not split further, so that a search does not follow one
constant to infinity. -/
def splitLimit : Int := 2 ^ 64

/-- Boolean structure comes first, then the integer constant with the fewest values
left. The half that is searched first is the one closer to `0`, where the numbers in
a model usually are. -/
def chooseSplit (p : Problem) (sorts : Array (Option Srt)) (c : Cell) : Option Split :=
  let argument := Nat.fold p.nodes.size (init := (none : Option Nat)) fun i _ found =>
    found <|> chooseArgument c.get i (sorts.getD · none) p.nodes[i]
  match argument with
  | some a => some ⟨a, 0, false⟩
  | none =>
    let best := Nat.fold p.nodes.size (init := (none : Option (Nat × Option Nat))) fun i h best =>
      match p.nodes[i] with
      | .const _ _ =>
        let I := c.get i
        if I.point?.isSome then best
        else
          let width := match I with
            | ⟨some l, some h⟩ => some (h - l).toNat
            | _ => none
          match best, width with
          | none, _ => some (i, width)
          | some (_, none), some _ => some (i, width)
          | some (_, some w'), some w => if w < w' then some (i, width) else best
          | some _, _ => best
      | _ => best
    best.bind fun (i, _) =>
      let I := c.get i
      let k := splitPoint I
      if k.natAbs > splitLimit then none
      else some ⟨i, k, closestToZero I > k⟩

/-! ## Search -/

/-- Search a cell. `split` chooses where to split, `steps` is the number of cells
that may still be visited, and `depth` bounds the recursion. Returns the steps
left. -/
def search (p : Problem) (split : Cell → Option Split) :
    (depth : Nat) → (steps : Nat) → Cell → Result × Nat
  | 0, steps, _ | _, steps@0, _ => (.unknown "step limit reached", steps)
  | depth + 1, steps + 1, c =>
    let c := propagate p 8 c
    if c.empty then (.unsat, steps)
    else
      let m := candidate p c
      if p.holds m.assignment then (.sat m, steps)
      else
        match split c with
        | none => (.unknown "a cell that cannot be split", steps)
        | some ⟨i, k, upperFirst⟩ =>
          let lower := c.meet i (.atMost k)
          let upper := c.meet i (.atLeast (k + 1))
          let (first, second) := if upperFirst then (upper, lower) else (lower, upper)
          match search p split depth steps first with
          | (.sat m, steps) => (.sat m, steps)
          | (.unsat, steps) => search p split depth steps second
          | (.unknown r, steps) =>
            -- The other half may still have a model.
            match search p split depth steps second with
            | (.sat m, steps) => (.sat m, steps)
            | (_, steps) => (.unknown r, steps)

def engine : Engine where
  name := "cells"
  run p limits :=
    (search p (chooseSplit p p.sorts) (limits.steps + 1) limits.steps (initial p)).1

end Eremos.Cells
