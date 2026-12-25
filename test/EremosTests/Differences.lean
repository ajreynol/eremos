import Eremos.Cover.Arithmetic

/-! Tests for the bounds on differences: random systems, for which a simple method also finds out whether
there is a solution. -/

namespace Eremos.Cover.DifferencesTests

/-- The next number of a simple generator. -/
def next (seed : Nat) : Nat := (seed * 1103515245 + 12345) % 2147483648

/-- The variables `0` to `3` stand for themselves, and the others are the differences of two. -/
def pairs : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (3, 1)]

def start : Simplex × Differences :=
  let s := (List.range 4).foldl (fun s _ => (s.addVar true).2) ({} : Simplex)
  let s := pairs.foldl (init := s) fun s (x, y) =>
    (s.addRow (if x < y then [(x, 1), (y, -1)] else [(y, -1), (x, 1)])).2
  let d := (List.range 4).foldl (fun d _ => d.add none) ({} : Differences)
  (s, pairs.foldl (fun d p => d.add (some p)) d)

/-- The numbers `x` and `y`, where `4` is for `0`, whose difference a variable is. -/
def endsOf (v : Nat) : Nat × Nat := if v < 4 then (v, 4) else pairs[v - 4]!

/-- Whether there is a solution: no way from a number back to itself has a negative sum, or `0` if one of
the bounds on it is strict. -/
def isFeasible (s : Simplex) : Bool := Id.run do
  let less (a b : Limit) : Bool := a.value < b.value || a.value == b.value && a.strict && !b.strict
  let mut best : Array (Option Limit) := Array.replicate 25 none
  let improve (best : Array (Option Limit)) (a b : Nat) (l : Limit) : Array (Option Limit) :=
    if best[5 * a + b]!.all (less l ·) then best.set! (5 * a + b) (some l) else best
  for v in [0:10] do
    let (x, y) := endsOf v
    if let some h := s.hi[v]! then best := improve best x y h
    if let some l := s.lo[v]! then best := improve best y x { l with value := -l.value }
  for c in [0:5] do
    for a in [0:5] do
      for b in [0:5] do
        if let (some l, some m) := (best[5 * a + c]!, best[5 * c + b]!) then best := improve best a b (l.add m)
  return (List.range 5).all fun a => best[6 * a]!.all fun l => 0 < l.value || l.value == 0 && !l.strict

/-- Whether the values satisfy all bounds. -/
def isSolution (s : Simplex) (d : Differences) : Bool :=
  (List.range 10).all fun v =>
    let x := d.valueAt v
    (s.lo[v]!.all fun l => l.value < x || l.value == x && !l.strict) &&
      (s.hi[v]!.all fun h => x < h.value || x == h.value && !h.strict)

/-- Whether the sum of bounds is a contradiction, in which all variables cancel out. -/
def isContradiction (s : Simplex) (bounds : List Nat) : Bool := Id.run do
  let mut sum : Limit := { value := 0 }
  let mut counts : Array Int := Array.replicate 5 0
  for k in bounds do
    let (x, y) := endsOf (k / 2)
    let (x, y) := if k % 2 == 1 then (y, x) else (x, y)
    let some l := if k % 2 == 1 then s.lo[k / 2]! else s.hi[k / 2]! | return false
    sum := sum.add (if k % 2 == 1 then { l with value := -l.value } else l)
    counts := (counts.modify x (· + 1)).modify y (· - 1)
  return counts.all (· == 0) && (sum.value < 0 || sum.value == 0 && sum.strict)

/-- Set and remove bounds at random, and compare the results. Counts how often there was a solution, and
how often not, or returns `none` if something is wrong. -/
def run (seed steps : Nat) (fractions : Bool) : Option (Nat × Nat) := Id.run do
  let (s, d) := start
  let mut (s, d, seed) := (s, d, seed)
  -- The bounds that were replaced, the last one first.
  let mut undo : List (Nat × Bool × Option Limit) := []
  let mut counts := (0, 0)
  for _ in [0:steps] do
    seed := next seed
    let v := seed / 7 % 10
    let lower := seed / 1000 % 2 == 0
    seed := next seed
    let value : Rat := mkRat (seed / 100 % 21 - 10 : Int) (if fractions then seed / 50000 % 4 + 1 else 1)
    let b : Limit := { value, strict := fractions && seed / 300000 % 3 == 0 }
    let old := if lower then s.lo[v]! else s.hi[v]!
    if old.all fun o => if lower then !b.below o else !b.above o then
      undo := (v, lower, old) :: undo
      s := s.putBound v lower (some b)
      d := d.setBound s v lower (some b) true
    let (outcome, d', _) := d.solve
    d := d'
    match outcome with
    | .feasible =>
      unless isFeasible s && isSolution s d do return none
      counts := (counts.1 + 1, counts.2)
    | .cycle bounds =>
      unless !isFeasible s && isContradiction s bounds do return none
      counts := (counts.1, counts.2 + 1)
      -- Take back some of the bounds, until there is a solution, and maybe more.
      seed := next seed
      let mut more := seed / 100 % 4
      while !undo.isEmpty && (more != 0 || !isFeasible s) do
        if isFeasible s then more := more - 1
        let some (v, lower, old) := undo.head? | break
        undo := undo.tail
        s := s.putBound v lower old
        d := d.setBound s v lower old false
    | .tooLarge => return none
  return some counts

#guard (run 1 400 false).any fun (yes, no) => yes > 50 && no > 50
#guard (run 2 400 true).any fun (yes, no) => yes > 50 && no > 50
#guard (List.range 40).all fun seed => (run (100 + seed) 60 (seed % 2 == 0)).isSome

-- Numbers that are too large are left to the simplex.
#guard !((start.2.setBound start.1 0 true (some { value := 2 ^ 60 }) true).enabled)

/-- Two integers, and the variable for `a * x + b * y`. -/
def rowOf (a b : Int) : Bounds :=
  let s := (({} : Simplex).addVar.2.addVar.2.addRow [(0, a), (1, b)]).2
  { simplex := s, whyLo := #[0, 0, 0], whyHi := #[0, 0, 0] : Bounds }.addDifferences

#guard (rowOf 1 (-1)).differences.enabled && (rowOf (-1) 1).differences.enabled
#guard !(rowOf 1 1).differences.enabled && !(rowOf 2 (-1)).differences.enabled
-- With `x ≤ 3` and `y - x ≤ -5`, the simplex goes on with values that satisfy these.
#guard
  let s := (rowOf (-1) 1).putBound 0 false (some { value := 3 }) true
  let s := s.putBound 2 false (some { value := -5 }) true
  let s := { s with differences := s.differences.solve.2.1 }.leaveDifferences
  let value (v : Nat) : Rat := s.simplex.value[v]!
  s.simplex.suspects.isEmpty && value 0 ≤ 3 && value 1 - value 0 ≤ -5 && value 2 == value 1 - value 0

end Eremos.Cover.DifferencesTests
