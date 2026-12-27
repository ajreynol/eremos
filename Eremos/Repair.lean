import Eremos.Engine
import Eremos.Linear

/-!
# Repairing an assignment

This engine only looks for models. It starts from any values for the constants, and
changes one at a time until every assertion holds.

* **A Boolean term has a distance**: how far it is from having the other value. A
  comparison is further from it if its sides are further apart, a conjunction adds the
  distances of the arguments that are false, and a disjunction takes the least.
* **A move comes from a wish.** To make a false assertion true, the wish goes down
  through the operators: a sum that must grow by 6 asks this of each of its terms, and a
  product `x * y` that must be 6 while `y` is 2 asks `x` to be 3. A wish that reaches a
  constant is a move.
* **The best of these moves is made** if it lowers the sum of all distances. If none
  does, the comparisons in the way get more weight, until one does.

Nothing here is proven or has to be: the solver evaluates the problem in the model.
-/

namespace Eremos.Repair

/-- How the value of a term follows from the values of others. A number stands for
itself, and a bit-vector for the number without a sign. A Boolean term has its distance
instead: positive if it is false, and negative if it is true. -/
inductive Def where
  | constant
  | literal (value : Int)
  | sum (const : Int) (terms : Array (Nat × Int))
  /-- `const + Σ terms` is `0`, or it is at least `0`. -/
  | compare (equal : Bool) (const : Int) (terms : Array (Nat × Int))
  | product (a b : Nat)
  | all (args : Array Nat)
  | any (args : Array Nat)
  | not (a : Nat)
  /-- Two Boolean terms are equal. -/
  | same (a b : Nat)
  | ite (cond a b : Nat)
  | other (op : Op) (args : List (Nat × Srt))
deriving Inhabited

structure Graph where
  defs : Array Def
  sorts : Array Srt
  /-- The terms that have to be true. -/
  roots : Array Nat
  isRoot : Array Bool
  /-- The terms whose value uses that of a term. In a sum, it has a coefficient. -/
  uses : Array (Array (Nat × Int))
  constants : Array Nat
  lo : Array (Option Int)
  hi : Array (Option Int)
  /-- The work of computing a term. It is high if there are terms of the kind `other`. -/
  price : Nat

/-! ## Building the graph -/

/-- The arguments, with their coefficients in a sum. -/
def Def.args : Def → List (Nat × Int)
  | .sum _ ts | .compare _ _ ts => ts.toList
  | .product a b | .same a b => [(a, 0), (b, 0)]
  | .all as | .any as => as.toList.map (·, 0)
  | .not a => [(a, 0)]
  | .ite c a b => [(c, 0), (a, 0), (b, 0)]
  | .other _ as => as.map fun (a, _) => (a, 0)
  | _ => []

/-- The arguments of nested applications of `op`. -/
partial def flatten (p : Problem) (op : Op) (i : Nat) (acc : Array Nat) : Array Nat :=
  match p.nodes[i]! with
  | ⟨o, args⟩ => if o == op then args.foldl (fun acc a => flatten p op a acc) acc else acc.push i

def define (p : Problem) (sorts : Array Srt) (linears : Array Linear) (i : Nat) : Def :=
  let compare (equal : Bool) (x : Linear) : Def := .compare equal x.const x.terms.toArray
  let linear (a : Nat) : Linear := linears[a]!
  if sorts[i]! != .bool && linear i != .term i then .sum (linear i).const (linear i).terms.toArray
  else match p.nodes[i]! with
  | ⟨.const _ _, _⟩ => .constant
  | ⟨.bool b, _⟩ => .literal (if b then -1000000 else 1000000)
  | ⟨.and, _⟩ => .all (flatten p .and i #[])
  | ⟨.or, _⟩ => .any (flatten p .or i #[])
  | ⟨.not, [a]⟩ => .not a
  | ⟨.eq, [a, b]⟩ =>
    if sorts[a]! == .bool then .same a b else compare true ((linear a).sub (linear b))
  | ⟨.le, [a, b]⟩ => compare false ((linear b).sub (linear a))
  | ⟨.wordLt, [a, b]⟩ => compare false (((linear b).sub (linear a)).add { const := -1 })
  | ⟨.ite, [c, a, b]⟩ => .ite c a b
  | ⟨.mul, [a, b]⟩ => .product a b
  | ⟨op, args⟩ => .other op (args.map fun a => (a, sorts[a]!))

/-- The terms that the assertions need, and what they are. Bounds on a constant are not
a term but limit the moves. -/
def build (p : Problem) : Graph := Id.run do
  let size := p.nodes.size
  let sorts := p.sorts.map (·.getD .bool)
  let linears := p.linears
  let mut lo : Array (Option Int) := Array.replicate size none
  let mut hi := lo
  for i in [0:size] do
    if let .word w := sorts[i]! then
      lo := lo.set! i (some 0)
      hi := hi.set! i (some (2 ^ w - 1 : Nat))
  let mut roots := #[]
  let mut needed := Array.replicate size false
  let mut isRoot := needed
  for i in p.asserts.foldl (fun acc a => flatten p .and a acc) #[] do
    if isRoot[i]! then continue
    isRoot := isRoot.set! i true
    let negated := match p.nodes[i]! with
      | ⟨.not, [a]⟩ => some a
      | _ => none
    match define p sorts linears (negated.getD i), negated.isSome with
    | .compare equal const #[(t, a)], negative =>
      -- `const + a * t` is at least `0`, or `0`, or less than `0`.
      if p.nodes[t]!.op matches .const _ _ && !(equal && negative) then
        let (least, most) :=
          if equal then (some const, some const) else
          if negative then (none, some (const + 1)) else (some const, none)
        -- `a * t ≥ -c` for `least`, and `a * t ≤ -c` for `most`
        let mut (below, above) : Option Int × Option Int := (none, none)
        if let some c := least then
          if a > 0 then below := some (-(c.fdiv a)) else above := some (c.fdiv (-a))
        if let some c := most then
          if a > 0 then above := some ((-c).fdiv a) else below := some (-((-c).fdiv (-a)))
        if let some b := below then lo := lo.modify t fun l => some (max b (l.getD b))
        if let some b := above then hi := hi.modify t fun h => some (min b (h.getD b))
        needed := needed.set! t true
        isRoot := isRoot.set! i (equal && const % a != 0)
        unless isRoot[i]! do continue
    | _, _ => pure ()
    roots := roots.push i
    needed := needed.set! i true
  let mut defs := Array.replicate size (.literal 0)
  let mut uses := Array.replicate size #[]
  let mut constants := #[]
  let mut price := 4
  for k in [0:size] do
    let i := size - 1 - k
    if needed[i]! then
      let d := define p sorts linears i
      defs := defs.set! i d
      if d matches .constant then constants := constants.push i
      if d matches .other .. then price := 20
      for (a, k) in d.args do
        needed := needed.set! a true
        uses := uses.modify a (·.push (i, k))
  return { defs, sorts, roots, isRoot, uses, constants, lo, hi, price }

/-! ## Values -/

/-- The distance of a comparison that is off by `n`. Being wrong at all counts for most
of it. -/
@[inline] def distance (weight : Nat) (n : Int) : Int := weight * (16 + n.natAbs.log2 : Nat)

def toVal : Srt → Int → Val
  | .bool, n => .bool (n < 0)
  | .int, n => .int n
  | .word w, n => .word w (.ofInt w n)
  -- `engine` declines problems with other sorts.
  | _, n => .int n

def ofVal : Val → Int
  | .bool b => if b then -16 else 16
  | .int n => n
  | .word _ x => x.toNat
  | _ => 0

@[inline] def total (values : Array Int) (const : Int) (terms : Array (Nat × Int)) : Int :=
  terms.foldl (fun acc (t, a) => acc + a * values[t]!) const

/-- The value of a term. For a sum or a comparison, `n` is the value of the sum. -/
def Graph.eval (g : Graph) (weights : Array Nat) (values : Array Int) (n : Int) (i : Nat) : Int :=
  match g.defs[i]! with
  | .constant => values[i]!
  | .literal v => v
  | .sum .. => n
  | .compare equal _ _ =>
    let w := weights[i]!
    if equal then if n = 0 then -distance w 0 else distance w n
    else if n < 0 then distance w n else -distance w (n + 1)
  | .product a b => values[a]! * values[b]!
  | .all as => Id.run do
    let mut wrong := 0
    let mut least : Int := -1000000000
    for a in as do
      let d := values[a]!
      if d > 0 then wrong := wrong + d else if d > least then least := d
    return if wrong > 0 then wrong else least
  | .any as => Id.run do
    let mut right := 0
    let mut least : Int := 1000000000
    for a in as do
      let d := values[a]!
      if d < 0 then right := right + d else if d < least then least := d
    return if right < 0 then right else least
  | .not a => -values[a]!
  | .same a b =>
    let (x, y) := (values[a]!, values[b]!)
    let d := min x.natAbs y.natAbs
    if (x < 0) == (y < 0) then -d else d
  | .ite c a b => if values[c]! < 0 then values[a]! else values[b]!
  | .other op args =>
    ((op.eval {} (args.map fun (a, s) => toVal s values[a]!)).map ofVal).getD 0

/-! ## Moves -/

/-- What a term should be. -/
inductive Wish where
  | truth (b : Bool)
  | least (n : Int)
  | most (n : Int)
  | exactly (n : Int)

structure Move where
  const : Nat
  value : Int
deriving Inhabited

/-- How many moves to compare. -/
def maxMoves : Nat := 60

/-- How much work to do to find moves. A term that is shared is visited for each path to
it, and there can be too many paths. -/
def maxMovesWork : Nat := 3000

/-- Moves, and the work it took to find them. -/
structure Moves where
  found : Array Move := #[]
  work : Nat := 0
deriving Inhabited

def Moves.push (ms : Moves) (m : Move) : Moves := { ms with found := ms.found.push m }

/-- What `term` has to be if `coefficient * term + rest`, which is `now`, has a wish. -/
def shift (value coefficient now : Int) : Wish → List Wish
  | .least n =>
    if n ≤ now then [] else
    if coefficient > 0 then [.least (value - (now - n).fdiv coefficient)]
    else [.most (value + (now - n).fdiv (-coefficient))]
  | .most n =>
    if now ≤ n then [] else
    if coefficient > 0 then [.most (value + (n - now).fdiv coefficient)]
    else [.least (value - (n - now).fdiv (-coefficient))]
  | .exactly n =>
    let q := (n - now).fdiv coefficient
    if n = now then [] else
    if (n - now) % coefficient = 0 then [.exactly (value + q)]
    else [.exactly (value + q), .exactly (value + q + 1)]
  | .truth _ => []

/-- The nearest value that the bounds of a constant allow. -/
def Graph.clamp (g : Graph) (i : Nat) (n : Int) : Int :=
  let n := match g.lo[i]! with
    | some l => max l n
    | none => n
  match g.hi[i]! with
  | some h => min h n
  | none => n

/-- The moves that may grant a wish. -/
partial def Graph.moves (g : Graph) (values : Array Int) (random : Nat) (i : Nat) (wish : Wish)
    (acc : Moves) : Moves := Id.run do
  if acc.found.size ≥ maxMoves || acc.work ≥ maxMovesWork then return acc
  let acc := { acc with work := acc.work + 2 }
  let now := values[i]!
  let ofSum (const : Int) (ts : Array (Nat × Int)) (wish : Wish) (acc : Moves) := Id.run do
    let now := total values const ts
    let mut acc := { acc with work := acc.work + 3 * ts.size }
    for k in [0:ts.size] do
      let (t, a) := ts[(k + random) % ts.size]!
      for w in shift values[t]! a now wish do acc := g.moves values random t w acc
    return acc
  match wish with
  | .truth b =>
    if (now < 0) == b then return acc
    match g.defs[i]! with
    | .constant => return acc.push ⟨i, -now⟩
    | .compare equal c ts =>
      if equal then
        if b then return ofSum c ts (.exactly 0) acc
        else return ofSum c ts (.least 1) (ofSum c ts (.most (-1)) acc)
      else return ofSum c ts (if b then .least 0 else .most (-1)) acc
    | .all as | .any as =>
      let mut acc := { acc with work := acc.work + as.size }
      for k in [0:as.size] do acc := g.moves values random as[(k + random) % as.size]! wish acc
      return acc
    | .not a => return g.moves values random a (.truth !b) acc
    | .same x y =>
      return g.moves values random y (.truth (0 ≤ values[y]!))
        (g.moves values random x (.truth (0 ≤ values[x]!)) acc)
    | .ite c x y =>
      let chosen := values[c]! < 0
      let acc := g.moves values random (if chosen then x else y) wish acc
      return g.moves values random c (.truth !chosen) acc
    | _ => return acc
  | _ =>
    let target := match wish with
      | .least n | .most n | .exactly n => n
      | .truth _ => 0
    let done : Bool := match wish with
      | .least n => n ≤ now
      | .most n => now ≤ n
      | _ => target == now
    if done then return acc
    match g.defs[i]! with
    | .constant =>
      let n := g.clamp i target
      return if n = now then acc else acc.push ⟨i, n⟩
    | .sum c ts => return ofSum c ts wish acc
    | .product a b =>
      let (x, y) := (values[a]!, values[b]!)
      let mut acc := acc
      if x = 0 && y = 0 then
        for t in [a, b] do
          for n in [1, -1] do acc := g.moves values random t (.exactly n) acc
      if y ≠ 0 then for w in shift x y now wish do acc := g.moves values random a w acc
      if x ≠ 0 then for w in shift y x now wish do acc := g.moves values random b w acc
      return acc
    | .ite c x y =>
      let chosen := values[c]! < 0
      let acc := g.moves values random (if chosen then x else y) wish acc
      return g.moves values random c (.truth !chosen) acc
    | .other op args =>
      let mut acc := acc
      match op, args with
      | .mod _, [(a, _)] =>
        acc := g.moves values random a (.exactly (values[a]! + target - now)) acc
      | .div k, [(a, _)] => acc := g.moves values random a (.exactly (target * k)) acc
      | .wordBinary .add w, [(a, _), (b, _)] =>
        for (x, y) in [(a, b), (b, a)] do
          acc := g.moves values random x (.exactly ((target - values[y]!) % (2 ^ w : Nat))) acc
      | .extract _ l, [(a, _)] =>
        acc := g.moves values random a (.exactly (values[a]! + (target - now) * 2 ^ l)) acc
      | _, _ =>
        for (a, s) in args do
          if let .word w := s then
            let bit := 2 ^ (random % w)
            acc := g.moves values random a (.exactly (values[a]!.toNat ^^^ bit : Nat)) acc
            acc := g.moves values random a (.exactly target) acc
          if s matches .bool then
            acc := g.moves values random a (.truth (0 ≤ values[a]!)) acc
      return acc
    | _ => return acc

/-- The comparisons that keep a term from being true, or false. -/
partial def Graph.blame (g : Graph) (values : Array Int) (i : Nat) (acc : Array Nat) :
    Array Nat := Id.run do
  if acc.size ≥ 200 then return acc
  let now := values[i]!
  let nearest (as : Array Nat) := as.foldl (init := as[0]!) fun b a =>
    if values[a]!.natAbs < values[b]!.natAbs then a else b
  match g.defs[i]! with
  | .compare .. => return acc.push i
  | .all as =>
    if now > 0 then
      return as.foldl (fun acc a => if values[a]! > 0 then g.blame values a acc else acc) acc
    else return if as.isEmpty then acc else g.blame values (nearest as) acc
  | .any as =>
    if now < 0 then
      return as.foldl (fun acc a => if values[a]! < 0 then g.blame values a acc else acc) acc
    else return if as.isEmpty then acc else g.blame values (nearest as) acc
  | .not a => return g.blame values a acc
  | .same a b => return g.blame values (nearest #[a, b]) acc
  | .ite c a b => return g.blame values (if values[c]! < 0 then a else b) acc
  | _ => return acc

/-! ## The search -/

/-- A term that changed, and what it was. -/
structure Change where
  term : Nat
  value : Int
  sum : Int
deriving Inhabited

structure State where
  values : Array Int
  /-- The value of the sum in each sum and comparison. -/
  sums : Array Int
  weights : Array Nat
  /-- The terms that depend on a term, in order, once they were needed. -/
  cones : Array (Option (Array Nat))
  /-- The roots that are false, and where each is in this list. -/
  wrong : Array Nat
  position : Array Nat
  random : UInt64
  /-- When a constant may change again. -/
  free : Array Nat
  /-- For the change that is being made: its number, the terms with a new argument, and
  how much their sums change. -/
  round : Nat := 0
  touched : Array Nat
  pending : Array Int
  changes : Array Change := #[]
  work : Nat := 0

/-- A random number, and the next state of the generator. -/
def randomNat (seed : UInt64) : Nat × UInt64 :=
  let x := seed ^^^ (seed <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  ((x >>> 11).toNat, x)

def State.next (s : State) : Nat × State :=
  let (n, random) := randomNat s.random
  (n, { s with random })

/-- The terms that depend on `i`, in order. -/
def Graph.cone (g : Graph) (i : Nat) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := g.uses[i]!.toList.map (·.1)
  let mut found := #[]
  repeat
    match todo with
    | [] => break
    | a :: rest =>
      todo := rest
      unless seen.contains a do
        seen := seen.insert a
        found := found.push a
        todo := g.uses[a]!.foldl (fun acc (b, _) => b :: acc) todo
  return found.qsort (· < ·)

def State.cone (s : State) (g : Graph) (i : Nat) : Array Nat × State :=
  match s.cones[i]! with
  | some c => (c, s)
  | none =>
    let c := g.cone i
    (c, { s with cones := s.cones.set! i (some c), work := s.work + 10 * c.size })

/-- Tell the terms that use a term that it changed by `change`. -/
@[specialize] partial def touch (uses : Array (Nat × Int)) (round : Nat) (change : Int) (k : Nat)
    (touched : Array Nat) (pending : Array Int) : Array Nat × Array Int :=
  if h : k < uses.size then
    let (t, a) := uses[k]
    if touched[t]! = round then
      if a = 0 then touch uses round change (k + 1) touched pending
      else touch uses round change (k + 1) touched (pending.modify t (· + a * change))
    else touch uses round change (k + 1) (touched.set! t round) (pending.set! t (a * change))
  else (touched, pending)

/-- What became of the sum of all distances, and the parts of the state that changed. -/
structure Spread where
  total : Int
  values : Array Int
  sums : Array Int
  touched : Array Nat
  pending : Array Int
  changes : Array Change
deriving Inhabited

/-- Compute the touched terms in a cone again. -/
partial def Graph.spread (g : Graph) (weights : Array Nat) (cone : Array Nat) (round k : Nat)
    (total : Int) (values sums : Array Int) (touched : Array Nat) (pending : Array Int)
    (changes : Array Change) : Spread :=
  if h : k < cone.size then
    let i := cone[k]
    if touched[i]! = round then
      let (old, sum) := (values[i]!, sums[i]!)
      let n := sum + pending[i]!
      let new := g.eval weights values n i
      if new = old then
        if n = sum then g.spread weights cone round (k + 1) total values sums touched pending changes
        else g.spread weights cone round (k + 1) total values (sums.set! i n) touched pending
          (changes.push ⟨i, old, sum⟩)
      else
        let (touched, pending) := touch g.uses[i]! round (new - old) 0 touched pending
        let total := if g.isRoot[i]! then total + (max new 0 - max old 0) else total
        g.spread weights cone round (k + 1) total (values.set! i new) (sums.set! i n) touched
          pending (changes.push ⟨i, old, sum⟩)
    else g.spread weights cone round (k + 1) total values sums touched pending changes
  else ⟨total, values, sums, touched, pending, changes⟩

/-- Give a term a new value, and compute what depends on it. Returns what this does to the
sum of all distances. -/
def State.set (s : State) (g : Graph) (i : Nat) (new : Int) : Int × State :=
  let (cone, s) := s.cone g i
  let ⟨values, sums, weights, cones, wrong, position, random, free, round, touched, pending,
    changes, work⟩ := s
  let round := round + 1
  let old := values[i]!
  let total := if g.isRoot[i]! then max new 0 - max old 0 else 0
  let changes := (changes.shrink 0).push ⟨i, old, sums[i]!⟩
  let (touched, pending) := touch g.uses[i]! round (new - old) 0 touched pending
  let r := g.spread weights cone round 0 total (values.set! i new) sums touched pending changes
  (r.total, { values := r.values, sums := r.sums, weights, cones, wrong, position, random, free,
              round, touched := r.touched, pending := r.pending,
              work := work + cone.size / 4 + g.price * r.changes.size + 5, changes := r.changes })

/-- What a move does to the sum of all distances. -/
def State.try (s : State) (g : Graph) (m : Move) : Int × State :=
  let (total, s) := s.set g m.const m.value
  let ⟨values, sums, weights, cones, wrong, position, random, free, round, touched, pending,
    changes, work⟩ := s
  let values := changes.foldl (fun values c => values.set! c.term c.value) values
  let sums := changes.foldl (fun sums c => sums.set! c.term c.sum) sums
  (total, { values, sums, weights, cones, wrong, position, random, free, round, touched, pending,
            changes, work })

/-- Note whether a root is wrong. -/
def State.note (s : State) (i : Nat) : State :=
  let p := s.position[i]!
  if s.values[i]! > 0 then
    if p < s.wrong.size then s
    else { s with position := s.position.set! i s.wrong.size, wrong := s.wrong.push i }
  else if p < s.wrong.size then
    let last := s.wrong.back!
    let position := (s.position.set! last p).set! i 1000000000
    { s with position, wrong := (s.wrong.set! p last).pop }
  else s

/-- Give a term a new value for good. -/
def State.make (s : State) (g : Graph) (i : Nat) (new : Int) : State := Id.run do
  let mut s := (s.set g i new).2
  for c in s.changes do
    if g.isRoot[c.term]! then s := s.note c.term
  return s

/-- Give more weight to what is in the way. -/
def State.raise (s : State) (g : Graph) (i : Nat) : State := Id.run do
  let mut s := s
  for j in g.blame s.values i #[] do
    s := { s with weights := s.weights.modify j (· + 1) }
    s := s.make g j (g.eval s.weights s.values s.sums[j]! j)
  return s

/-- Start again, from zeros or from small random values. -/
def State.start (g : Graph) (seed : UInt64) (zeros : Bool)
    (cones : Array (Option (Array Nat))) (work : Nat) : State := Id.run do
  let size := g.defs.size
  let mut values := Array.replicate size 0
  let mut seed := seed
  for i in g.constants do
    let (n, seed') := randomNat seed
    seed := seed'
    values := values.set! i <| if g.sorts[i]! == .bool then if zeros || n % 2 == 0 then 16 else -16
      else g.clamp i (if zeros then 0 else (n % 3 : Nat) - 1)
  let weights := Array.replicate size 1
  let mut sums := Array.replicate size 0
  for i in [0:size] do
    match g.defs[i]! with
    | .sum c ts | .compare _ c ts => sums := sums.set! i (total values c ts)
    | _ => pure ()
    values := values.set! i (g.eval weights values sums[i]! i)
  let mut s : State :=
    { values, sums, weights, cones, work, wrong := #[],
      position := Array.replicate size 1000000000, random := seed,
      free := Array.replicate size 0, touched := Array.replicate size 0,
      pending := Array.replicate size 0 }
  for i in g.roots do s := s.note i
  return s

def firstPatience : Nat := 1000

/-- What a search has done and, if it was successful, the values. -/
structure Found where
  values : Option (Array Int)
  moves : Nat
  restarts : Nat
  steps : Nat
  /-- The fewest roots that were wrong at the same time. -/
  fewest : Nat

/-- Make moves until every root is true. -/
def search (g : Graph) (limit : Nat) : Found := Id.run do
  let mut s := State.start g 88172645463325252 true (Array.replicate g.defs.size none) 0
  let mut time := 0
  -- Start again when this many moves did not make fewer roots wrong than ever before.
  let mut patience := firstPatience
  let mut fewest := s.wrong.size
  let mut since := 0
  let mut starts := 0
  let mut moves := 0
  let mut least := fewest
  repeat
    if s.wrong.isEmpty then
      return { values := some s.values, moves, restarts := starts, steps := s.work, fewest := 0 }
    if s.work ≥ limit then break
    time := time + 1
    if s.wrong.size < fewest then
      fewest := s.wrong.size
      least := min least fewest
      since := time
    if time - since > patience then
      starts := starts + 1
      s := State.start g s.random (starts % 2 == 0) s.cones (s.work + 10 * g.defs.size)
      time := 0
      since := 0
      fewest := s.wrong.size
      patience := patience + patience / 5
      continue
    let mut choices : Moves := {}
    for _ in [0:3] do
      let (r, s') := s.next
      s := s'
      choices := g.moves s.values (r / 65536) s.wrong[r % s.wrong.size]! (.truth true) choices
    s := { s with work := s.work + choices.work + 10 * choices.found.size + 10 }
    let mut best : Option Move := none
    let mut lowest : Int := 0
    for m in choices.found do
      let (change, s') := s.try g m
      s := s'
      if s.free[m.const]! ≤ time && (best.isNone || change < lowest) then
        best := some m
        lowest := change
    if lowest ≥ 0 then
      for _ in [0:1] do
        if s.wrong.isEmpty then break
        let (r, s') := s.next
        s := s'.raise g s'.wrong[r % s'.wrong.size]!
    if let some m := best then
      let (r, s') := s.next
      s := { s' with free := s'.free.set! m.const (time + 3 + r % 10) }.make g m.const m.value
      moves := moves + 1
  return { values := none, moves, restarts := starts, steps := s.work, fewest := least }

/-- The model that a search found. -/
def model (p : Problem) (g : Graph) (values : Array Int) : Model :=
  g.constants.foldl (init := {}) fun m i =>
    match p.nodes[i]!.op with
    | .const x srt => m.set x (toVal srt values[i]!)
    | _ => m

def find (p : Problem) (limit : Nat) : Traced (Option Model) := do
  let g := build p
  let found := search g limit
  tell {
    part := "search", words := [("wrong", toString found.fewest)]
    counts := [("moves", found.moves), ("restarts", found.restarts), ("steps", found.steps)] }
  return found.values.map (model p g)

/-- Whether the engine knows the sorts and the operators: all terms are Booleans, integers and bit-vectors, and
there are no declared functions or quantifiers. A term of another sort would have the value `0` (`ofVal`). -/
def handles (p : Problem) : Bool :=
  p.sorts.all (· matches some .bool | some .int | some (.word _)) &&
    p.nodes.all fun n => !(n.op matches .apply .. | .var .. | .forall .. | .witness .. | .distinct)

/-- For bit-vectors alone, covers find every model that this engine finds, so it leaves
these problems to them. -/
def engine : Engine where
  name := "repair"
  first _ := 15000000
  most := 100000000
  handles := handles
  run p limits := do
    if !handles p then return .unknown "there are functions, quantifiers, or terms that are not Booleans, integers or bit-vectors"
    else if p.nodes.any (·.op matches .const _ .int) then
      match ← find p limits.steps with
      | some m => return .candidate m
      | none => return .unknown "step limit reached"
    else return .unknown "there are no integers"

end Eremos.Repair
