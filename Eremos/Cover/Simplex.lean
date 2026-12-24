import Std.Data.HashMap

/-!
# Simplex

Finds rational values for variables such that every row equation holds and every
variable is within its bounds, or a row that shows there are none. This is the
"general simplex" of Dutertre and de Moura (CAV 2006), with integer coefficients.

Nothing here is proven: what it finds is checked.
-/

namespace Eremos.Cover

/-- `den * basic = Σ coeffs[k] * vars[k]`, with `den > 0` and increasing `vars`. -/
structure Row where
  basic : Nat
  den : Int
  vars : Array Nat
  coeffs : Array Int
deriving Inhabited, Repr

namespace Row

/-- The position of a variable. -/
def find (r : Row) (v : Nat) : Option Nat := Id.run do
  let mut lo := 0
  let mut hi := r.vars.size
  for _ in [0:64] do
    if lo ≥ hi then break
    let mid := (lo + hi) / 2
    if r.vars[mid]! < v then lo := mid + 1 else hi := mid
  return if r.vars[lo]? == some v then some lo else none

/-- Divide by the greatest common divisor. -/
def normalize (r : Row) : Row := Id.run do
  let mut g := r.den.natAbs
  for c in r.coeffs do
    if g == 1 then return r
    g := g.gcd c.natAbs
  if g ≤ 1 then return r
  return { r with den := r.den / g, coeffs := r.coeffs.map (· / (g : Int)) }

/-- Replace the variable `x` with coefficient `c` in `r` by its definition `d`. Also
returns the variables that are new in the row, and those that are gone. -/
def substitute (r : Row) (c : Int) (d : Row) : Row × Array Nat × Array Nat := Id.run do
  let x := d.basic
  let g : Int := c.natAbs.gcd d.den.natAbs
  let m := d.den / g
  let k := c / g
  let mut vars := Array.mkEmpty (r.vars.size + d.vars.size)
  let mut coeffs := Array.mkEmpty (r.vars.size + d.vars.size)
  let mut fresh := #[]
  let mut gone := #[]
  let mut i := 0
  let mut j := 0
  while i < r.vars.size || j < d.vars.size do
    let u := r.vars.getD i (2 ^ 60)
    let v := d.vars.getD j (2 ^ 60)
    if u < v then
      if u != x then
        vars := vars.push u
        coeffs := coeffs.push (m * r.coeffs[i]!)
      i := i + 1
    else if v < u then
      vars := vars.push v
      coeffs := coeffs.push (k * d.coeffs[j]!)
      fresh := fresh.push v
      j := j + 1
    else
      let a := m * r.coeffs[i]! + k * d.coeffs[j]!
      if a != 0 then
        vars := vars.push u
        coeffs := coeffs.push a
      else gone := gone.push u
      i := i + 1
      j := j + 1
  return (normalize { r with den := m * r.den, vars, coeffs }, fresh, gone)

end Row

structure Simplex where
  rows : Array Row := #[]
  /-- The row in which each variable is basic, if any. -/
  rowOf : Array (Option Nat) := #[]
  /-- The rows that mention each variable that is not basic, without repetition. -/
  cols : Array (Array Nat) := #[]
  value : Array Rat := #[]
  lo : Array (Option Int) := #[]
  hi : Array (Option Int) := #[]
  /-- Every basic variable that is out of bounds is here, among others. -/
  suspects : Array Nat := #[]
  /-- The number of row updates so far. -/
  work : Nat := 0
deriving Inhabited

namespace Simplex

def addVar (s : Simplex) : Nat × Simplex :=
  (s.rowOf.size, { s with
    rowOf := s.rowOf.push none, cols := s.cols.push #[], value := s.value.push 0
    lo := s.lo.push none, hi := s.hi.push none })

/-- Add a variable that is a combination of others, in increasing order. -/
def addRow (s : Simplex) (terms : List (Nat × Int)) : Nat × Simplex := Id.run do
  let (v, s) := s.addVar
  let mut s := s
  let r := s.rows.size
  let mut row : Row :=
    { basic := v, den := 1, vars := (terms.map (·.1)).toArray, coeffs := (terms.map (·.2)).toArray }
  -- A row is about variables that are not basic.
  for (u, _) in terms do
    if let some d := s.rowOf[u]! then
      if let some k := row.find u then
        row := (row.substitute row.coeffs[k]! s.rows[d]!).1
        s := { s with work := s.work + 1 }
  for u in row.vars do s := { s with cols := s.cols.modify u (·.push r) }
  let value := terms.foldl (fun x (u, c) => x + (c : Rat) * s.value[u]!) 0
  return (v, { s with
    rows := s.rows.push row, rowOf := s.rowOf.set! v (some r), value := s.value.set! v value })

@[inline] def belowLo (s : Simplex) (v : Nat) : Bool := match s.lo[v]! with
  | some l => s.value[v]! < (l : Rat)
  | none => false

@[inline] def aboveHi (s : Simplex) (v : Nat) : Bool := match s.hi[v]! with
  | some h => (h : Rat) < s.value[v]!
  | none => false

@[inline] def outOfBounds (s : Simplex) (v : Nat) : Bool := s.belowLo v || s.aboveHi v

/-- Change the value of a variable that is not basic, and of those that depend on it. -/
def setValue (s : Simplex) (v : Nat) (x : Rat) : Simplex := Id.run do
  let delta := x - s.value[v]!
  if delta == 0 then return s
  let mut s := { s with value := s.value.set! v x }
  for r in s.cols[v]! do
    let row := s.rows[r]!
    if let some k := row.find v then
      s := { s with
        work := s.work + 1
        value := s.value.modify row.basic (· + (row.coeffs[k]! : Rat) / row.den * delta) }
      if s.outOfBounds row.basic then s := { s with suspects := s.suspects.push row.basic }
  return s

/-- Make `x` basic in row `r`, in place of the variable that is. -/
def pivot (s : Simplex) (r x : Nat) : Simplex := Id.run do
  let row := s.rows[r]!
  let some k := row.find x | return s
  let a := row.coeffs[k]!
  -- den * basic = a * x + rest, so a * x = den * basic - rest.
  let sign : Int := if a < 0 then -1 else 1
  let mut vars := Array.mkEmpty row.vars.size
  let mut coeffs := Array.mkEmpty row.vars.size
  let mut placed := false
  for i in [0:row.vars.size] do
    let v := row.vars[i]!
    if !placed && row.basic < v then
      vars := vars.push row.basic
      coeffs := coeffs.push (sign * row.den)
      placed := true
    if i != k then
      vars := vars.push v
      coeffs := coeffs.push (-sign * row.coeffs[i]!)
  if !placed then
    vars := vars.push row.basic
    coeffs := coeffs.push (sign * row.den)
  let new := Row.normalize { basic := x, den := sign * a, vars, coeffs }
  let old := row.basic
  let col := s.cols[x]!
  let mut s := { s with
    rows := s.rows.set! r new
    rowOf := (s.rowOf.set! x (some r)).set! old none
    cols := (s.cols.set! x #[]).set! old #[r]
    work := s.work + 1 }
  for i in col do
    if i != r then
      let other := s.rows[i]!
      if let some k := other.find x then
        s := { s with rows := s.rows.set! i default }
        let (other, fresh, gone) := other.substitute other.coeffs[k]! new
        let mut cols := s.cols
        s := { s with cols := #[] }
        for v in fresh do cols := cols.modify v (·.push i)
        for v in gone do cols := cols.modify v (·.erase i)
        s := { s with rows := s.rows.set! i other, cols, work := s.work + 1 }
  return s

inductive Outcome where
  | feasible
  /-- The basic variable of a row cannot reach its bound, the lower one if `lower`. -/
  | infeasible (row : Nat) (lower : Bool)
  | limit
deriving Inhabited

/-- Look for values within the bounds, with at most `fuel` pivots. -/
partial def solve (s : Simplex) (fuel : Nat) (count : Nat := 0) : Outcome × Simplex := Id.run do
  -- The first basic variable that is out of bounds.
  let suspects := s.suspects.filter fun v => s.rowOf[v]!.isSome && s.outOfBounds v
  let s := { s with suspects }
  let some v := suspects.min? | return (.feasible, s)
  let some r := s.rowOf[v]! | return (.limit, s)
  if count ≥ fuel then return (.limit, s)
  let lower := s.belowLo v
  let row := s.rows[r]!
  -- Something in the row that can move the right way. At first, one that is in few rows.
  -- Later the first one, which cannot go on forever.
  let mut entering : Option (Nat × Nat) := none
  for k in [0:row.vars.size] do
    let u := row.vars[k]!
    let up := (0 < row.coeffs[k]!) == lower
    let free : Bool := match if up then s.hi[u]! else s.lo[u]! with
      | some b => if up then decide (s.value[u]! < b) else decide (b < s.value[u]!)
      | none => true
    if free then
      let size := if count < 200 then s.cols[u]!.size else 0
      if entering.all fun (_, n) => size < n then entering := some (u, size)
  let some (x, _) := entering | return (.infeasible r lower, s)
  let some target := (if lower then s.lo[v]! else s.hi[v]!) | return (.limit, s)
  let s := (s.pivot r x).setValue v target
  solve s fuel (count + 1)

/-- Replace a bound, and move the variable to within it if it is not basic. If its bounds then
contradict each other, it stays, so that it is within the older one when this one is removed. -/
def setBound (s : Simplex) (v : Nat) (lower : Bool) (b : Int) : Simplex :=
  let s := if lower then { s with lo := s.lo.set! v (some b) }
    else { s with hi := s.hi.set! v (some b) }
  if !s.outOfBounds v then s
  else if s.rowOf[v]!.isSome then { s with suspects := s.suspects.push v }
  else match s.lo[v]!, s.hi[v]! with
    | some l, some h => if h < l then s else s.setValue v b
    | _, _ => s.setValue v b

end Simplex

end Eremos.Cover
