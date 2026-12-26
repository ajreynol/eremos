import Eremos.Cover.Sample

/-!
# Looking for a point with roots

Where equations have no rational solution, some variables have to be roots of polynomials. This finds a
point at which the conditions nearly hold, and gives each equation a variable of its own, whose value is a
root of it. The variables come in an order in which each equation only has variables that are known, and
one more. For each there is an interval that has the root, whatever the earlier ones are in theirs.

None of this is exact. `Eremos/Roots.lean` checks what comes out.
-/

namespace Eremos.Cover

namespace Near

/-- A variable that is a root of a polynomial, between two numbers. The polynomial has negative values
below the root if it `rises`. -/
structure Root where
  var : Nat
  poly : Polynomial
  lower : Rat
  upper : Rat
  rises : Bool
deriving Inhabited

structure Point where
  /-- The values of all variables, which are only near for the roots. -/
  value : Array Rat
  roots : List Root
deriving Inhabited

open Sample

def variables (x : Polynomial) : List Nat := (x.flatMap (·.1)).eraseDups

/-- The derivative with respect to a variable. -/
def derive (x : Polynomial) (v : Nat) : Polynomial :=
  x.filterMap fun (m, a) => match m.count v with
    | 0 => none
    | n => some (m.erase v, a * n)

/-- The same polynomial for all its multiples. -/
def normal (x : Polynomial) : Polynomial :=
  let x := x.mergeSort fun a b => decide (a.1 ≤ b.1)
  let divisor : Nat := x.foldl (fun d (_, a) => d.gcd a.natAbs) 0
  let d : Int := if (x.head?).any (·.2 < 0) then -divisor else divisor
  if d == 0 then [] else x.map fun (m, a) => (m, a / d)

/-- The equations without those that follow from earlier ones near the point, because their derivatives
depend on those of the earlier ones. -/
def independent (value : Array Rat) (equations : List Polynomial) : List Polynomial := Id.run do
  let mut rows : Array (Nat × Array Float) := #[]
  let mut result := #[]
  for e in equations do
    let mut row := Array.replicate value.size (0 : Float)
    for v in variables e do
      row := row.set! v (toFloat (near (evaluate (value[·]!) (derive e v) * max value[v]!.abs (1 / 16)) 60))
    let largest (row : Array Float) : Nat × Float := row.zipIdx.foldl (init := (0, 0)) fun best (x, v) =>
      if best.2 < x.abs then (v, x.abs) else best
    let size := (largest row).2
    for (v, other) in rows do
      let factor := row[v]! / other[v]!
      row := row.zipWith (fun x y => x - factor * y) other
    let (v, left) := largest row
    if left ≤ 1e-6 * size then continue
    rows := rows.push (v, row)
    result := result.push e
  return result.toList

/-- Give each equation a variable that is in no other equation that comes later in the list, if there is
such an order. -/
def order (value : Array Rat) (equations : List Polynomial) : Option (List (Nat × Polynomial)) := do
  let mut left := equations
  let mut done := []
  for _ in equations do
    let found := left.findSome? fun e =>
      let others := left.filter (· != e)
      let free := (variables e).filter fun v => others.all fun x => !(variables x).contains v
      -- The value changes most with this variable.
      let slopes := free.map fun v =>
        (v, (evaluate (value[·]!) (derive e v)).abs * (value[v]!.abs + 1 / 16))
      let best := slopes.foldl (init := (none : Option (Nat × Rat))) fun best s =>
        if s.2 != 0 && best.all (·.2 < s.2) then some s else best
      best.map fun (v, _) => (v, e)
    let (v, e) ← found
    left := left.filter (· != e)
    done := (v, e) :: done
  return done

/-- The width of the smallest intervals, relative to the size of the number. -/
def finest : Rat := 1 / 2 ^ 40

/-- Compute a root, given the values of the other variables and the widths of their intervals. -/
def refine (value widths : Array Rat) (v : Nat) (e : Polynomial) : Option (Rat × Rat × Root) := do
  let slope := derive e v
  let mut x := value[v]!
  for _ in [0:4] do
    let value := value.set! v x
    let d := evaluate (value[·]!) slope
    guard (d != 0)
    let step := evaluate (value[·]!) e / d
    -- It should be near already.
    guard (step.abs ≤ (x.abs + 1) / 1000)
    x := near (x - step) 100
  let value := value.set! v x
  let d := evaluate (value[·]!) slope
  guard (d != 0)
  -- How far the others can move it.
  let moved := (variables e).foldl (init := (0 : Rat)) fun sum u =>
    if u == v || widths[u]! == 0 then sum
    else sum + (evaluate (value[·]!) (derive e u)).abs * widths[u]!
  let least := 2 * moved / d.abs + (x.abs + 1) * finest
  let r := simplest least (2 * least)
  let root : Root := {
    var := v, poly := e, lower := simplest (x - 2 * r) (x - r), upper := simplest (x + r) (x + 2 * r)
    rises := 0 < d }
  return (x, 2 * r, root)

/-- Give the equations variables that are roots of them, starting from values that are near. -/
def arrange (equations : List Polynomial) (size : Nat) (value : Array Rat) : Option Point := do
  let equations := independent value (equations.map normal).eraseDups
  -- An equation that holds exactly needs no root, unless it has a variable that is one.
  let mut chosen := equations.filter fun x => evaluate (value[·]!) x != 0
  let mut all ← order value chosen
  for _ in equations do
    let more := equations.filter fun x =>
      !chosen.contains x && (variables x).any fun v => all.any (·.1 == v)
    if more.isEmpty then break
    chosen := more ++ chosen
    all ← order value chosen
  let mut value := value
  let mut widths := Array.replicate size (0 : Rat)
  let mut roots := #[]
  for (v, e) in all do
    let (x, width, root) ← refine value widths v e
    value := value.set! v x
    widths := widths.set! v width
    roots := roots.push root
  return { value, roots := roots.toList }

/-- Look for a point like `Sample.search`, but with roots. There can be different ways to choose these. -/
def search (conditions : Array (Polynomial × Condition)) (size : Nat) (start : Array Rat) :
    List Point × Nat := Id.run do
  let (left, solved) := solveEquations conditions size (circles := false)
  let active := (left.toList.flatMap fun (x, _) => variables x).eraseDups
  let ones := start.map fun q => if q < 0 then (-1 : Rat) else 1
  let equations (conditions : Array (Polynomial × Condition)) := conditions.toList.filterMap fun (x, c) =>
    if c == .zero then some x else none
  let mut work := 0
  for start in [start.map (near · 4), ones] do
    let (found, more) := climb left size active start (isNear := true)
    work := work + more
    let some value := found | continue
    let mut value := value
    let mut defined := []
    for s in solved do
      if let .defined v x a := s then
        value := value.set! v (evaluate (value[·]!) x / a)
        defined := Polynomial.add [([v], a)] (x.scale [] (-1)) :: defined
    -- The equations as they are make the easiest claims, but may have no order.
    -- An inequality that only nearly holds is an equation there.
    let tight := conditions.toList.filterMap fun (x, c) =>
      if c == .nonneg && evaluate (value[·]!) x < 0 then some x else none
    let points := (arrange (equations conditions ++ tight) size value).toList ++
      (arrange (equations left ++ defined ++ tight) size value).toList
    if !points.isEmpty then return (points, work)
  return ([], work)

end Near

end Eremos.Cover
