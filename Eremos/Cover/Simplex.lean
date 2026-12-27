import Std.Data.HashMap
import Eremos.Rational
import Eremos.Span

/-!
# Simplex

Finds rational values for variables such that every row equation holds and every
variable is within its bounds, or a row that shows there are none. This is the
"general simplex" of Dutertre and de Moura (CAV 2006), with integer coefficients.

A bound can be strict. As in that paper, a value is `value + shift * ε` for an `ε` that is greater
than `0` and less than every positive number, and `x > 1` is `x ≥ 1 + ε`. In the end, `epsilon` is
a number that is small enough.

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

/-- More than any variable. Larger literals are slow, since they are read from a string where they
are used. -/
@[inline] def noVariable : Nat := 4294967295

namespace Row

/-- The position of a variable, or a number that is too large. These loops are functions that call
themselves, because Lean allocates less for them than for loops with several variables. -/
partial def position (vars : Array Nat) (v lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if vars[mid]! < v then position vars v (mid + 1) hi else position vars v lo mid
  else if h : lo < vars.size then if vars[lo] == v then lo else noVariable
  else noVariable

/-- The position of a variable, if it is there. -/
@[inline] def find (r : Row) (v : Nat) : Option Nat :=
  let k := position r.vars v 0 r.vars.size
  if k == noVariable then none else some k

/-- Divide by the greatest common divisor. -/
def normalize (r : Row) : Row := Id.run do
  let mut g := r.den.natAbs
  for c in r.coeffs do
    if g == 1 then return r
    g := Rational.gcd g c.natAbs
  if g ≤ 1 then return r
  return { r with den := r.den / g, coeffs := r.coeffs.map (· / (g : Int)) }

/-- The variables and coefficients of `m * r + k * d` without the variable `x`, from the positions `i`
in `r` and `j` in `d` on. Also gives the variables that are new, and those that are gone. -/
partial def merge (r d : Row) (x : Nat) (m k : Int) (i j : Nat) (vars : Array Nat)
    (coeffs : Array Int) (fresh gone : Array Nat) : Array Nat × Array Int × Array Nat × Array Nat :=
  let u := if h : i < r.vars.size then r.vars[i] else noVariable
  let v := if h : j < d.vars.size then d.vars[j] else noVariable
  if u < v then
    if u == x then merge r d x m k (i + 1) j vars coeffs fresh gone
    else
      let c := r.coeffs[i]!
      merge r d x m k (i + 1) j (vars.push u) (coeffs.push (if m == 1 then c else m * c)) fresh gone
  else if v < u then
    let c := d.coeffs[j]!
    merge r d x m k i (j + 1) (vars.push v) (coeffs.push (if k == 1 then c else k * c))
      (fresh.push v) gone
  else if u == noVariable then (vars, coeffs, fresh, gone)
  else
    let a := m * r.coeffs[i]! + k * d.coeffs[j]!
    if a == 0 then merge r d x m k (i + 1) (j + 1) vars coeffs fresh (gone.push u)
    else merge r d x m k (i + 1) (j + 1) (vars.push u) (coeffs.push a) fresh gone

/-- Replace the variable `x` with coefficient `c` in `r` by its definition `d`. Also
returns the variables that are new in the row, and those that are gone. -/
def substitute (r : Row) (c : Int) (d : Row) : Row × Array Nat × Array Nat :=
  let g : Int := Rational.gcd c.natAbs d.den.natAbs
  let m := d.den / g
  let size := r.vars.size + d.vars.size
  let (vars, coeffs, fresh, gone) :=
    merge r d d.basic m (c / g) 0 0 (Array.mkEmpty size) (Array.mkEmpty size) #[] #[]
  (normalize { r with den := m * r.den, vars, coeffs }, fresh, gone)

end Row

structure Simplex where
  rows : Array Row := #[]
  /-- The row in which each variable is basic, if any. -/
  rowOf : Array (Option Nat) := #[]
  /-- The rows that mention each variable that is not basic. A column can be long, so rows that no
  longer mention the variable stay for a while, and then can be there twice. -/
  cols : Array (Array Nat) := #[]
  /-- How many rows too many each column has. -/
  stale : Array Nat := #[]
  value : Array Rat := #[]
  /-- How many times `ε` to add to each value. -/
  shift : Array Rat := #[]
  /-- Whether any bound was ever strict. If not, there are no shifts. -/
  strict : Bool := false
  epsilon : Rat := 1
  /-- Whether the values of each variable need not be integers. -/
  isReal : Array Bool := #[]
  lo : Array (Option Limit) := #[]
  hi : Array (Option Limit) := #[]
  /-- Every basic variable that is out of bounds is here, among others. -/
  suspects : Array Nat := #[]
  /-- A place for a mark for each row. They are all `0` between two steps. -/
  marks : ByteArray := .empty
  /-- The number of row updates so far. -/
  work : Nat := 0
  pivots : Nat := 0
deriving Inhabited

namespace Simplex

def addVar (s : Simplex) (isReal : Bool := false) : Nat × Simplex :=
  (s.rowOf.size, { s with
    rowOf := s.rowOf.push none, cols := s.cols.push #[], stale := s.stale.push 0
    value := s.value.push 0
    shift := s.shift.push 0, isReal := s.isReal.push isReal
    lo := s.lo.push none, hi := s.hi.push none })

/-- Add a variable that is a combination of others, in increasing order. -/
def addRow (s : Simplex) (terms : List (Nat × Int)) : Nat × Simplex := Id.run do
  let (v, s) := s.addVar (terms.any fun (u, _) => s.isReal[u]!)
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
  let sum (values : Array Rat) : Rat :=
    terms.foldl (fun x (u, c) => Rational.add x (Rational.mul c values[u]!)) 0
  let (value, shift) := (sum s.value, if s.strict then sum s.shift else 0)
  return (v, { s with
    marks := s.marks.push 0
    rows := s.rows.push row, rowOf := s.rowOf.set! v (some r), value := s.value.set! v value
    shift := s.shift.set! v shift })

/-- The least shift for a variable at a lower bound. For an upper one, it is the opposite. -/
@[inline] def shiftOf (l : Limit) : Rat := if l.strict then 1 else 0

@[inline] def belowLo (s : Simplex) (v : Nat) : Bool := match s.lo[v]! with
  | some l =>
    let x := s.value[v]!
    x < l.value || (s.strict && x == l.value && s.shift[v]! < shiftOf l)
  | none => false

@[inline] def aboveHi (s : Simplex) (v : Nat) : Bool := match s.hi[v]! with
  | some h =>
    let x := s.value[v]!
    h.value < x || (s.strict && x == h.value && -shiftOf h < s.shift[v]!)
  | none => false

@[inline] def outOfBounds (s : Simplex) (v : Nat) : Bool := s.belowLo v || s.aboveHi v

/-- Whether a variable is less than its upper bound, or greater than its lower one if not `up`. -/
@[inline] def canMove (s : Simplex) (v : Nat) (up : Bool) : Bool :=
  match if up then s.hi[v]! else s.lo[v]! with
  | some b =>
    let x := s.value[v]!
    if up then x < b.value || (s.strict && x == b.value && s.shift[v]! < -shiftOf b)
    else b.value < x || (s.strict && x == b.value && shiftOf b < s.shift[v]!)
  | none => true

/-- The number of rows that mention a variable that is not basic. -/
@[inline] def uses (s : Simplex) (v : Nat) : Nat := s.cols[v]!.size - s.stale[v]!

/-- Take the rows out of a column that are too many. -/
def clean (s : Simplex) (v : Nat) : Simplex :=
  if s.stale[v]! == 0 then s
  else
    let { marks, rows, cols, .. } := s
    let s := { s with marks := .empty }
    let (col, marks) := cols[v]!.foldl (init := (#[], marks)) fun (col, marks) i =>
      if marks.get! i != 0 || (rows[i]!.find v).isNone then (col, marks)
      else (col.push i, marks.set! i 1)
    let marks := col.foldl (init := marks) (·.set! · 0)
    let s := { s with marks }
    { s with cols := s.cols.set! v col, stale := s.stale.set! v 0 }

/-- How many steps it counts to work with `count` numbers, one of which is this long. With short ones,
that is `1`. -/
@[inline] def workFor (x : Nat) (count : Nat := 2) : Nat :=
  let words := x.log2 / 64
  if words == 0 then 1 else 1 + words * count

/-- Move a variable that is not basic to a bound, and those that depend on it with it. -/
def moveTo (s : Simplex) (v : Nat) (b : Limit) (lower : Bool) : Simplex := Id.run do
  let e := if lower then shiftOf b else -shiftOf b
  let delta := b.value - s.value[v]!
  let deltaShift := if s.strict then e - s.shift[v]! else 0
  if delta == 0 && deltaShift == 0 then return s
  let mut s := { s.clean v with value := s.value.set! v b.value }
  if deltaShift != 0 then s := { s with shift := s.shift.set! v e }
  for r in s.cols[v]! do
    let row := s.rows[r]!
    if let some k := row.find v then
      let c := Rational.ratio row.coeffs[k]! row.den
      s := { s with work := s.work + workFor s.value[row.basic]!.den }
      if delta != 0 then
        let x := Rational.add s.value[row.basic]! (Rational.mul c delta)
        s := { s with value := s.value.set! row.basic x }
      if deltaShift != 0 then
        let x := Rational.add s.shift[row.basic]! (Rational.mul c deltaShift)
        s := { s with shift := s.shift.set! row.basic x }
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
    stale := (s.stale.set! x 0).set! old 0
    work := s.work + workFor new.den.natAbs new.vars.size, pivots := s.pivots + 1 }
  for i in col do
    if i != r then
      let other := s.rows[i]!
      if let some k := other.find x then
        s := { s with rows := s.rows.set! i default }
        let (other, fresh, gone) := other.substitute other.coeffs[k]! new
        let mut cols := s.cols
        s := { s with cols := #[] }
        for v in fresh do cols := cols.modify v (·.push i)
        let mut stale := s.stale
        s := { s with stale := #[] }
        for v in gone do stale := stale.modify v (· + 1)
        let work := s.work + workFor other.den.natAbs other.vars.size
        s := { s with rows := s.rows.set! i other, cols, stale, work }
        for v in gone do
          if s.cols[v]!.size < 2 * s.stale[v]! then s := s.clean v
  return s

inductive Outcome where
  | feasible
  /-- The basic variable of a row cannot reach its bound, the lower one if `lower`. -/
  | infeasible (row : Nat) (lower : Bool)
  | limit
deriving Inhabited

/-- After this much work, there are no more pivots. Only long numbers need that much. -/
def maxWork : Nat := 1000000

/-- Look for values within the bounds, with at most `fuel` pivots. -/
partial def solve (s : Simplex) (fuel : Nat) (count : Nat := 0) (most : Nat := s.work + maxWork) :
    Outcome × Simplex := Id.run do
  -- The first basic variable that is out of bounds.
  let suspects := s.suspects.filter fun v => s.rowOf[v]!.isSome && s.outOfBounds v
  let s := { s with suspects }
  let some v := suspects.min? | return (.feasible, s)
  let some r := s.rowOf[v]! | return (.limit, s)
  if count ≥ fuel || s.work > most then return (.limit, s)
  let lower := s.belowLo v
  let row := s.rows[r]!
  -- Something in the row that can move the right way. At first, one that is in few rows.
  -- Later the first one, which cannot go on forever.
  let mut entering : Option (Nat × Nat) := none
  for k in [0:row.vars.size] do
    let u := row.vars[k]!
    let up := (0 < row.coeffs[k]!) == lower
    if s.canMove u up then
      let size := if count < 200 then s.uses u else 0
      if entering.all fun (_, n) => size < n then entering := some (u, size)
  let some (x, _) := entering | return (.infeasible r lower, s)
  let some target := (if lower then s.lo[v]! else s.hi[v]!) | return (.limit, s)
  let s := (s.pivot r x).moveTo v target lower
  solve s fuel (count + 1) most

/-- Replace a bound, and move the variable to within it if it is not basic. If its bounds then
contradict each other, it stays, so that it is within the older one when this one is removed. -/
def setBound (s : Simplex) (v : Nat) (lower : Bool) (b : Limit) : Simplex :=
  let s := if b.strict && !s.strict then { s with strict := true } else s
  let s := if lower then { s with lo := s.lo.set! v (some b) }
    else { s with hi := s.hi.set! v (some b) }
  if !s.outOfBounds v then s
  else if s.rowOf[v]!.isSome then { s with suspects := s.suspects.push v }
  else if Span.isEmpty ⟨s.lo[v]!, s.hi[v]!⟩ then s
  else s.moveTo v b lower

/-- How far a variable that is not basic can go down and up if all bounds have to hold, and the least step
such that integers stay integers. There is no room if that would move a variable that is `fixed`. -/
def room (s : Simplex) (v : Nat) (fixed : Nat → Bool) : Option Rat × Option Rat × Nat := Id.run do
  let least (x y : Option Rat) : Option Rat := match x, y with
    | some x, some y => some (min x y)
    | some x, none | none, some x => some x
    | none, none => none
  let x := s.value[v]!
  if fixed v then return (some 0, some 0, 1)
  let mut down := s.lo[v]!.map fun l => x - l.value
  let mut up := s.hi[v]!.map fun h => h.value - x
  let mut step := 1
  for r in s.cols[v]! do
    let row := s.rows[r]!
    if let some k := row.find v then
      let u := row.basic
      if fixed u then return (some 0, some 0, 1)
      let c := Rational.ratio row.coeffs[k]! row.den
      let y := s.value[u]!
      let below := s.lo[u]!.map fun l => (y - l.value) / c.abs
      let above := s.hi[u]!.map fun h => (h.value - y) / c.abs
      down := least down (if 0 < c then below else above)
      up := least up (if 0 < c then above else below)
      unless s.isReal[u]! do step := step.lcm c.den
      if down == some 0 && up == some 0 then return (down, up, step)
  return (down, up, step)

/-- Set a bound of a variable without looking at its value. -/
@[inline] def putBound (s : Simplex) (v : Nat) (lower : Bool) (b : Option Limit) : Simplex :=
  if lower then { s with lo := s.lo.set! v b } else { s with hi := s.hi.set! v b }

/-- Give all variables other values. The rows have to hold for these, or `evaluateRows` comes next. -/
def setValues (s : Simplex) (value : Nat → Rat) : Simplex :=
  { s with value := (Array.range s.value.size).map value, shift := s.shift.map fun _ => 0 }

/-- Work out the values of the basic variables from those of the others. -/
def evaluateRows (s : Simplex) : Simplex := Id.run do
  let mut values := s.value
  for row in s.rows do
    let mut sum : Rat := 0
    for k in [0:row.vars.size] do
      sum := Rational.add sum (Rational.mul row.coeffs[k]! values[row.vars[k]!]!)
    values := values.set! row.basic (sum / row.den)
  return { s with value := values }

/-- Look at all bounds again, after they or the values were changed. -/
def recheck (s : Simplex) : Simplex := Id.run do
  let mut s := s
  for v in [0:s.value.size] do
    for (b, lower) in [(s.lo[v]!, true), (s.hi[v]!, false)] do
      if let some b := b then s := s.setBound v lower b
  return s

/-- Choose `epsilon` such that all bounds hold with it. It is less than it could be, so that few
variables are at a bound that they need not be at. -/
def settle (s : Simplex) : Simplex := Id.run do
  if !s.strict then return s
  let mut most : Rat := 1
  for v in [0:s.value.size] do
    let (x, e) := (s.value[v]!, s.shift[v]!)
    if let some l := s.lo[v]! then
      if l.value < x && e < 0 then most := min most ((l.value - x) / e)
    if let some h := s.hi[v]! then
      if x < h.value && 0 < e then most := min most ((h.value - x) / e)
  return { s with epsilon := most / 2 }

/-- The value of a variable, with `epsilon` for `ε`. -/
@[inline] def valueAt (s : Simplex) (v : Nat) : Rat :=
  let x := s.value[v]!
  if s.strict then
    let e := s.shift[v]!
    if e == 0 then x else Rational.add x (Rational.mul e s.epsilon)
  else x

end Simplex

end Eremos.Cover
