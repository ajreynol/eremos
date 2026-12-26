import Eremos.Products

/-!
# Looking for a point

Finds rational numbers at which some polynomials have the right signs. Along one variable, with the
others fixed, the signs only change at the roots of polynomials in that variable. So the search moves
one variable at a time, to the interval between two roots in which most of the conditions hold. This
is a local search, which can fail, and it computes with floating-point numbers. What it returns is
checked with rational ones.

Equations are the exception, because hardly any move keeps them. So they are solved first: one that
has a variable with a constant factor and no power says what that variable is, and the points of a
circle `x * x + y * y = r * r` are those with `x = r * 2 * t / (1 + t * t)` and
`y = r * (1 - t * t) / (1 + t * t)`, all but one.
-/

namespace Eremos.Cover

/-- The number with the smallest denominator from `l` to `h`. -/
partial def simplest (l h : Rat) : Rat :=
  if l ≤ 0 && 0 ≤ h then 0
  else if h < 0 then -(simplest (-h) (-l))
  else
    let f := l.floor
    if f == l then f
    else if (f + 1 : Int) ≤ h then (f + 1 : Int)
    else f + 1 / simplest (1 / (h - f)) (1 / (l - f))

/-- A simple number near `x`, which differs by at most one part in `2 ^ bits`. -/
def near (x : Rat) (bits : Nat) : Rat :=
  let d := max x.abs (1 / 16) / (2 ^ bits : Nat)
  simplest (x - d) (x + d)

def toFloat (q : Rat) : Float :=
  let k := (max q.num.natAbs.log2 q.den.log2) - 1000
  Float.ofInt (q.num / (2 ^ k : Nat)) / Float.ofNat (max (q.den / 2 ^ k) 1)

def ofFloat (x : Float) : Rat :=
  if x.isNaN || x.isInf then 0
  else
    let (m, e) := x.frExp
    let n : Int := (m * 9007199254740992).toInt64.toInt
    if 53 ≤ e then (n * (2 ^ (e - 53).toNat : Nat) : Int) else mkRat n (2 ^ (53 - e).toNat)

/-- The sign that a polynomial must have. -/
inductive Condition where
  | nonneg | pos | zero | nonzero
deriving BEq, Inhabited

def Condition.holds (c : Condition) (x : Rat) : Bool := match c with
  | .nonneg => 0 ≤ x
  | .pos => 0 < x
  | .zero => x == 0
  | .nonzero => x != 0

/-- How a variable that was eliminated is computed. -/
inductive Solved where
  /-- It is a polynomial, divided by a number. -/
  | defined (v : Nat) (x : Polynomial) (den : Int)
  /-- `x` and `y` are on a circle, and `t` is where. -/
  | circle (x y t : Nat) (r : Rat)
deriving Inhabited

namespace Sample

def evaluate (value : Nat → Rat) (x : Polynomial) : Rat :=
  x.foldl (init := 0) fun sum (m, a) => sum + m.foldl (init := (a : Rat)) fun p t => p * value t

/-- Put `x / den` for a variable, and multiply by a power of `den`, which is even if the sign
matters. -/
def replace (v : Nat) (x : Polynomial) (den : Int) (y : Polynomial) : Polynomial := Id.run do
  let degree := y.foldl (fun n (m, _) => max n (m.count v)) 0
  if degree == 0 then return y
  let total := degree + degree % 2
  let mut powers : Array Polynomial := #[[([], 1)]]
  for _ in [0:degree] do powers := powers.push (powers.back!.mul x)
  let mut sum : Polynomial := []
  for (m, a) in y do
    let n := m.count v
    let rest := m.filter (· != v)
    sum := sum.add (powers[n]!.scale rest (a * den ^ (total - n)))
  return sum

/-- Put `r * 2 * t / (1 + t * t)` and `r * (1 - t * t) / (1 + t * t)` for two variables, and multiply
by a power of `1 + t * t`, and by an even one of the denominator of `r`. -/
def replaceCircle (u v t : Nat) (r : Rat) (y : Polynomial) : Polynomial := Id.run do
  let degree := y.foldl (fun n (m, _) => max n (m.count u + m.count v)) 0
  if degree == 0 then return y
  let powers (x : Polynomial) : Array Polynomial := Id.run do
    let mut all : Array Polynomial := #[[([], 1)]]
    for _ in [0:degree] do all := all.push (all.back!.mul x)
    return all
  let sines := powers [([t], 2)]
  let cosines := powers [([], 1), ([t, t], -1)]
  let sums := powers [([], 1), ([t, t], 1)]
  let total := degree + degree % 2
  let mut sum : Polynomial := []
  for (m, a) in y do
    let (i, j) := (m.count u, m.count v)
    let rest := m.filter fun w => w != u && w != v
    let x := (sines[i]!.mul cosines[j]!).mul sums[degree - i - j]!
    sum := sum.add (x.scale rest (a * r.num ^ (i + j) * (r.den : Int) ^ (total - i - j)))
  return sum

/-- The square root of a number that is a square. -/
def root? (q : Rat) : Option Rat :=
  if q < 0 then none
  else
    let (n, d) := (root q.num.natAbs, root q.den)
    if n * n == q.num.natAbs && d * d == q.den then some (mkRat n d) else none

/-- The most monomials in a polynomial after solving an equation. -/
def maxTerms : Nat := 400

/-- Solve equations for variables. Returns the conditions that are left. `fresh` is a new variable, for the
points of a circle if `circles`. -/
partial def solveEquations (conditions : Array (Polynomial × Condition)) (fresh : Nat)
    (solved : List Solved := []) (circles : Bool := true) : Array (Polynomial × Condition) × List Solved := Id.run do
  for i in [0:conditions.size] do
    let (e, .zero) := conditions[i]! | continue
    let atoms := (e.flatMap (·.1)).eraseDups
    let rest := conditions.eraseIdx! i
    -- A variable that is a polynomial in the others.
    for v in atoms do
      let some (_, a) := e.find? (·.1 == [v]) | continue
      if e.any fun (m, _) => m != [v] && m.contains v then continue
      let x := (e.filter (·.1 != [v])).map fun (m, b) => (m, -b)
      let next := rest.map fun (y, c) => (replace v x a y, c)
      if next.any (·.1.length > maxTerms) then continue
      return solveEquations next fresh (.defined v x a :: solved) circles
    -- A circle.
    if let (true, [([], c)], squares) := (circles, e.partition (·.1.isEmpty)) then
      if let [([u, u'], a), ([v, v'], b)] := squares then
        if u == u' && v == v' && a == b then
          if let some r := root? (mkRat (-c * a.sign) a.natAbs) then
            let next := rest.map fun (y, c) => (replaceCircle u v fresh r y, c)
            if next.any (·.1.length > maxTerms) then continue
            return solveEquations next (fresh + 1) (.circle u v fresh r :: solved) circles
  return (conditions, solved)

/-- A polynomial with floating-point numbers: a factor, and the variables with their powers. -/
abbrev Rough := Array (Float × List (Nat × Nat))

def rough (x : Polynomial) : Rough :=
  let most := x.foldl (fun n (_, a) => max n a.natAbs) 1
  (x.map fun (m, a) => (toFloat (mkRat a most), m.eraseDups.map fun t => (t, m.count t))).toArray

@[inline] def power (x : Float) (n : Nat) : Float := n.fold (init := 1.0) fun _ _ p => p * x

/-- The factors of the powers of one variable, where the others have values. -/
def along (x : Rough) (v : Nat) (point : FloatArray) : FloatArray := Id.run do
  let mut out : FloatArray := .empty
  for (a, m) in x do
    let mut a := a
    let mut n := 0
    for (t, k) in m do
      if t == v then n := k else a := a * power (point.get! t) k
    while out.size ≤ n do out := out.push 0
    out := out.set! n (out.get! n + a)
  return out

/-- The value at `x`, and a bound for the size of the summands. -/
def horner (p : FloatArray) (x : Float) : Float × Float := Id.run do
  let mut sum := 0.0
  let mut size := 0.0
  for i in [0:p.size] do
    let a := p.get! (p.size - 1 - i)
    sum := sum * x + a
    size := size * x.abs + a.abs
  return (sum, size)

/-- The roots from `l` to `h`, and points at which the polynomial is nearly `0`, in increasing order.
Between two extremes, there is at most one root. -/
partial def roots (p : FloatArray) (l h : Float) : Array Float := Id.run do
  let mut p := p
  while p.size > 0 && p.get! (p.size - 1) == 0 do p := ⟨p.data.pop⟩
  if p.size ≤ 1 then return #[]
  if p.size == 2 then
    let x := -p.get! 0 / p.get! 1
    return if l ≤ x && x ≤ h then #[x] else #[]
  let mut derivative : FloatArray := .empty
  for i in [1:p.size] do derivative := derivative.push (p.get! i * i.toFloat)
  let extremes := (roots derivative l h).push h
  let mut found := #[]
  let mut a := l
  let mut fa := (horner p a).1
  for b in extremes do
    let (fb, size) := horner p b
    if fa * fb < 0 then
      let mut x := a
      let mut y := b
      for _ in [0:50] do
        let z := (x + y) / 2
        if ((horner p z).1 < 0) == (fa < 0) then x := z else y := z
      -- Newton's method gives the other digits.
      let mut z := (x + y) / 2
      for _ in [0:3] do
        let next := z - (horner p z).1 / (horner derivative z).1
        if a ≤ next && next ≤ b then z := next
      found := found.push z
    else if fb.abs ≤ 1e-12 * size then found := found.push b
    a := b
    fa := fb
  return found

/-- What it costs if a condition does not hold at a value. The last case needs exact numbers. -/
@[inline] def judge (c : Condition) (value size : Float) : Option Bool :=
  if value.abs ≤ 1e-10 * size || value.isNaN then none
  else match c with
    | .nonneg | .pos => some (0 < value)
    | .zero => some false
    | .nonzero => some true

/-- The same if numbers need not be exact. Then an equation holds if the value is nearly `0`. Domains can be
small already, so that inequalities need more digits. -/
@[inline] def judgeNear (c : Condition) (value size : Float) : Bool :=
  let least := 1e-13 * size
  match c with
  | .nonneg => -least ≤ value
  | .pos => least < value
  | .zero => value.abs ≤ 1e-9 * size
  | .nonzero => least < value.abs

/-- The most moves for one start. -/
def maxMoves : Nat := 24

/-- How many steps it counts to evaluate a polynomial with exact numbers. -/
def exactWork : Nat := 10

/-- Further from `0` than this, no number is tried. -/
def farthest : Float := 1e9

/-- Look for a point, first near `start`. `size` is the number of variables, and `active` has those
that the conditions are about. With `isNear`, equations only have to hold nearly. -/
def climb (conditions : Array (Polynomial × Condition)) (size : Nat) (active : List Nat)
    (start : Array Rat) (isNear : Bool := false) : Option (Array Rat) × Nat := Id.run do
  let roughs := conditions.map fun (x, _) => rough x
  let mut point := start ++ Array.replicate (size - start.size) 0
  let mut fast : FloatArray := ⟨point.map toFloat⟩
  let mut weights := Array.replicate conditions.size 1
  let mut work := 0
  let exact (i : Nat) (point : Array Rat) : Bool :=
    let (x, c) := conditions[i]!
    c.holds (evaluate (point[·]!) x)
  let holds (i : Nat) (point : Array Rat) (fast : FloatArray) : Bool :=
    if isNear then
      let (value, size) := roughs[i]!.foldl (init := (0.0, 0.0)) fun (sum, size) (a, m) =>
        let a := m.foldl (init := a) fun a (t, k) => a * power (fast.get! t) k
        (sum + a, size + a.abs)
      judgeNear conditions[i]!.2 value size
    else exact i point
  for move in [0:maxMoves] do
    let wrong := (List.range conditions.size).filter fun i => !holds i point fast
    if wrong.isEmpty then return (some point, work)
    let mut best : Option (Nat × Nat × Rat) := none
    for v in active do
      unless wrong.any fun i => roughs[i]!.any fun (_, m) => m.any (·.1 == v) do continue
      -- The conditions about this variable, as polynomials in it.
      let mut lines : Array (Nat × FloatArray) := #[]
      let mut fixed := 0
      for i in [0:conditions.size] do
        if roughs[i]!.any fun (_, m) => m.any (·.1 == v) then
          lines := lines.push (i, along roughs[i]! v fast)
        else if wrong.contains i then fixed := fixed + weights[i]!
      let mut places := #[]
      let mut tries : Array Rat := #[]
      for (i, p) in lines do
        let found := roots p (-farthest) farthest
        if isNear && conditions[i]!.2 == .zero then tries := tries ++ found.map ofFloat
        places := places ++ found
        work := work + 2 * p.size
      places := places.qsort (· < ·)
      let mut last : Option Float := none
      for x in places do
        -- An equation can hold at the place itself.
        let q := near (ofFloat x) 30
        if q.den < 1000 then tries := tries.push q
        match last with
        | none => tries := tries.push (simplest (ofFloat (2 * x - 2 * x.abs - 2)) (ofFloat (x - x.abs / 8 - 0.125)))
        | some y =>
          if y < x then
            let d := (x - y) / 4
            tries := tries.push (simplest (ofFloat (y + d)) (ofFloat (x - d)))
        last := some x
      if let some x := last then
        tries := tries.push (simplest (ofFloat (x + x.abs / 8 + 0.125)) (ofFloat (2 * x + 2 * x.abs + 2)))
      for q in tries do
        if q == point[v]! then continue
        let x := toFloat q
        work := work + lines.size
        let mut cost := fixed
        for (i, p) in lines do
          let (value, size) := horner p x
          let quick := if isNear then some (judgeNear conditions[i]!.2 value size)
            else judge conditions[i]!.2 value size
          if quick.isNone then work := work + exactWork
          let good := match quick with
            | some good => good
            | none => exact i (point.set! v q)
          unless good do cost := cost + weights[i]!
        if best.all (cost < ·.1) then best := some (cost, v, q)
    let some (cost, v, q) := best | return (none, work)
    let now := wrong.foldl (fun n i => n + weights[i]!) 0
    -- Conditions that stay wrong count more and more.
    if now ≤ cost then for i in wrong do weights := weights.modify i (· + 1 + move / 4)
    point := point.set! v q
    fast := fast.set! v (toFloat q)
  return (none, work)

/-- Values for the variables that meet all conditions, and the work that it took. `size` is more than
every variable, and `start` has values to begin with. -/
def search (conditions : Array (Polynomial × Condition)) (size : Nat) (start : Array Rat) :
    Option (Array Rat) × Nat := Id.run do
  let (left, solved) := solveEquations conditions size
  let all := size + solved.length
  let active := (left.toList.flatMap fun (x, _) => x.flatMap (·.1)).eraseDups
  let ones := start.map fun q => if q < 0 then (-1 : Rat) else 1
  let mut work := 0
  for start in [start.map (near · 4), ones] do
    let (found, more) := climb left all active start
    work := work + more
    let some point := found | continue
    let mut point := point
    for s in solved do
      match s with
      | .defined v x a => point := point.set! v (evaluate (point[·]!) x / a)
      | .circle x y t r =>
        let t := point[t]!
        let d := 1 + t * t
        point := (point.set! x (r * 2 * t / d)).set! y (r * (1 - t * t) / d)
    if conditions.all fun (x, c) => c.holds (evaluate (point[·]!) x) then
      return (some point, work)
  return (none, work)

end Sample

end Eremos.Cover
