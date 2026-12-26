import Eremos.Circuit.Steps

/-!
# Sums of words with few adders

A word is often a sum of others: `a + 65599 * b - 3 * (a + 1)`. An adder needs many gates, so that it matters
how such a sum is built. This finds the sum, over terms that have to be built anyway, and builds it from
**rows**: a row is a term that is shifted by a number of bits. A factor is a sum of signed powers of two, with as
few of them as possible, so that `65599 * b` has three rows, `b * 2 ^ 16 + b * 2 ^ 6 - b`. All rows with
the same sign are added first, because `x - y` is `~(~x + y)`, with one adder.

Nothing here is trusted, because a step says that the two terms are the same sum (`Why.summed`).
-/

namespace Eremos.Circuit

/-- A number as signed powers of two, no two of them next to each other, which are as few as possible. -/
partial def digits (n : Int) (shift : Nat := 0) : List (Nat × Bool) :=
  if n == 0 then []
  else if n % 2 == 0 then digits (n / 2) (shift + 1)
  -- What is left can be divided by four.
  else if n % 4 == 1 then (shift, true) :: digits ((n - 1) / 4) (shift + 2)
  else (shift, false) :: digits ((n + 1) / 4) (shift + 2)

/-- The powers of two below `2 ^ w`. -/
def digitsBelow (w : Nat) (n : Int) : List (Nat × Bool) := (digits n).filter (·.1 < w)

/-- Which bits of a word may not be zero: those from the first number on, and below the second one. -/
abbrev Range := Nat × Nat

/-- The bits of a sum, and about how many gates an adder needs for it. -/
def Range.add (w : Nat) (a b : Range) : Range × Nat :=
  if a.1 ≥ a.2 then (b, 0)
  else if b.1 ≥ b.2 then (a, 0)
  else
    let (low, top) := (max a.1 b.1, min a.2 b.2)
    let all := (min a.1 b.1, max a.2 b.2)
    -- Without bits in common, there is nothing to carry.
    if top ≤ low then (all, 0) else ((all.1, min w (all.2 + 1)), 9 * (top - low) + 4 * (all.2 - top))

/-- The bits of each word that may not be zero, as far as that is easy to see. -/
def rangesOf (p : Problem) (sorts : Array (Option Srt)) : Array Range :=
  p.nodes.size.fold (init := Array.mkEmpty p.nodes.size) fun i _ ranges =>
    let get (a : Nat) : Range := ranges.getD a (0, 0)
    let literal (a : Nat) : Option Nat := Node.word? p.nodes[a]?
    ranges.push <| match sorts.getD i none with
      | some (.word w) => match p.nodes[i] with
        | ⟨.word _ k, []⟩ => (0, if k == 0 then 0 else k.log2 + 1)
        | ⟨.zeroExtend _, [a]⟩ => get a
        | ⟨.concat v, [a, b]⟩ =>
          let ((l, h), (l', h')) := (get a, get b)
          if l ≥ h then (l', h') else (if l' ≥ h' then l + v else l', h + v)
        | ⟨.extract h l, [a]⟩ => let (x, y) := get a; (x - l, min (y - l) (h + 1 - l))
        | ⟨.wordBinary f _, [a, b]⟩ =>
          let ((l, h), (l', h')) := (get a, get b)
          match f with
          | .and => (max l l', min h h')
          | .or | .xor => if l ≥ h then (l', h') else if l' ≥ h' then (l, h) else (min l l', max h h')
          | .add => (Range.add w (l, h) (l', h')).1
          | .mul => if l ≥ h || l' ≥ h' then (0, 0) else (min w (l + l'), min w (h + h'))
          | .udiv => (0, w)
          | .urem => (0, h)
          | .shl => match literal b with
            | some k => if k < w then (min w (l + k), min w (h + k)) else (0, 0)
            | none => (l, w)
          | .lshr => match literal b with
            | some k => (l - k, h - k)
            | none => (0, h)
        | ⟨.ite, [_, a, b]⟩ =>
          let ((l, h), (l', h')) := (get a, get b)
          if l ≥ h then (l', h') else if l' ≥ h' then (l, h) else (min l l', max h h')
        | _ => (0, w)
      | _ => (0, 0)

/-- How often each node is an argument of another one, or an assertion. -/
def usesOf (p : Problem) : Array Nat :=
  let count (uses : Array Nat) (i : Nat) : Array Nat := uses.modify i (· + 1)
  p.nodes.foldl (init := p.asserts.foldl (init := Array.replicate p.nodes.size 0) count)
    fun uses n => n.args.foldl count uses

/-- A word as a polynomial. In a problem with `n` nodes, the term `n + b` stands for `2 ^ b`, where `b` is a
node. -/
structure Multiplied where
  value : Polynomial
  /-- The terms of the polynomial, and those that cancel. -/
  terms : List Nat
  /-- How many levels they are below, and how many nodes there are on the way, with repetitions. -/
  depth : Nat
  size : Nat

/-- Use both polynomials, unless that gets too large. -/
def Multiplied.combine (w : Nat) (x y : Multiplied) (f : Polynomial → Polynomial → Polynomial) :
    Option Multiplied := do
  guard (x.value.length * y.value.length ≤ 4 * Polynomial.maxTerms && x.size + y.size ≤ 60)
  let value := (f x.value y.value).wrap w
  guard (value.length ≤ Polynomial.maxTerms && value.all (·.1.length ≤ 8))
  return { value, terms := y.terms.foldl (fun ts t => ts.insert t) x.terms
           depth := max x.depth y.depth + 1, size := x.size + y.size + 1 }

/-- A word as one or two polynomials. -/
structure Forms where
  /-- Everything is multiplied out, unless that gets too large. -/
  value : Option Multiplied := none
  /-- If it is a product, then its factors stay as they are. -/
  product : Option Multiplied := none
deriving Inhabited

def Forms.list (x : Forms) : List Multiplied := x.value.toList ++ x.product.toList

/-- The words that sums and products are. -/
def polynomialsOf (p : Problem) (sorts : Array (Option Srt)) : Array Forms :=
  p.nodes.size.fold (init := Array.mkEmpty p.nodes.size) fun i _ done =>
    let single (value : Polynomial) (terms : List Nat) : Multiplied := { value, terms, depth := 1, size := 1 }
    let term (a : Nat) : Multiplied := single (.term a) [a]
    let get (a : Nat) : Multiplied := match done.getD a {}, Node.word? p.nodes[a]? with
      | { value := some x, .. }, _ | { value := none, product := some x }, _ => x
      | _, some k => single (.constant k) []
      | _, none => term a
    let factor (a : Nat) : Multiplied := match (done.getD a {}).product with
      | some x => x
      | none => let x := get a; if x.value.length ≤ 1 then x else term a
    let both (w a b : Nat) (f : Polynomial → Polynomial → Polynomial) (isProduct := true) : Forms :=
      { value := (get a).combine w (get b) f
        product := if isProduct then (factor a).combine w (factor b) f else none }
    done.push <| match sorts.getD i none, p.nodes[i] with
      | some (.word w), ⟨.wordUnary .neg _, [a]⟩ => both w a a fun x _ => x.scale [] (-1)
      | some (.word w), ⟨.wordUnary .not _, [a]⟩ =>
        both w a a (isProduct := false) fun x _ => (x.scale [] (-1)).add (.constant (-1))
      | some (.word w), ⟨.wordBinary .add _, [a, b]⟩ => both w a b Polynomial.add (isProduct := false)
      | some (.word w), ⟨.wordBinary .mul _, [a, b]⟩ => both w a b Polynomial.mul
      | some (.word w), ⟨.wordBinary .shl _, [a, b]⟩ => match Node.word? p.nodes[b]? with
        | some k => both w a a fun x _ => if k < w then x.scale [] (2 ^ k : Nat) else []
        | none =>
          let power := single (.term (p.nodes.size + b)) [p.nodes.size + b]
          { value := (get a).combine w power Polynomial.mul
            product := (factor a).combine w power Polynomial.mul }
      | _, _ => {}

/-- What is known about the words of a problem. -/
structure Words where
  ranges : Array Range := #[]
  polynomials : Array Forms := #[]
  uses : Array Nat := #[]
deriving Inhabited

/-- A sum that is being found. -/
structure Flat where
  sum : Linear := {}
  /-- How many gates the nodes need that are taken apart, if nothing else uses them. -/
  saved : Nat := 0
  /-- The terms of the sum, and those that cancel. -/
  terms : List Nat := []
  /-- How many nodes may still be taken apart. -/
  fuel : Nat := 60
  /-- The longest way from the root to a term. -/
  depth : Nat := 0
deriving Inhabited

/-- About how many gates the library's circuit for a product needs, if a factor is known. -/
def costOfMultiple (w k : Nat) (r : Range) : Nat :=
  (w.fold (init := ((0, 0), 0)) fun i _ ((sum, cost) : Range × Nat) =>
    if k.testBit i then
      let (sum, more) := sum.add w (min w (r.1 + i), min w (r.2 + i))
      (sum, cost + more)
    else (sum, cost)).2

/-- Add `c` times the node `i` to a sum, and take the node apart if that is worth it. `isAlone` says that
nothing else needs it. -/
partial def Flat.addNode (t : Context) (words : Words) (replaced : Array (Option (Nat × Nat))) (w : Nat)
    (isRoot isAlone : Bool) (depth i : Nat) (c : Int) (f : Flat) : Flat :=
  let size (c : Int) : Nat := (digitsBelow w (Linear.wrap w { const := c }).const).length
  let asTerm : Flat := { f with
    sum := (f.sum.add ((Linear.term i).scale c)).wrap w, depth := max f.depth depth
    terms := if f.terms.contains i then f.terms else i :: f.terms }
  if (replaced.getD i none).isSome || f.fuel == 0 then asTerm
  else
    let next (cost : Nat) (constant : Int := 0) : Flat := { f with
      sum := (f.sum.add { const := constant }).wrap w, fuel := f.fuel - 1
      saved := if isAlone then f.saved + cost else f.saved }
    let go (a : Nat) (c : Int) (f : Flat) : Flat :=
      f.addNode t words replaced w false (isAlone && words.uses.getD a 2 ≤ 1) (depth + 1) a c
    let literal (a : Nat) : Option Nat := Node.word? (t.node a)
    let range (a : Nat) : Range := words.ranges.getD a (0, w)
    let multiple (k a : Nat) : Flat :=
      let d := (Linear.wrap w { const := c * k }).const
      if d == 0 then next (costOfMultiple w k (range a))
      else if isAlone && size d ≤ size c * size k || size d ≤ size c then
        go a d (next (costOfMultiple w k (range a)))
      else asTerm
    match t.node i with
    | some ⟨.word _ k, []⟩ => { next 0 (c * k) with depth := max f.depth depth }
    | some ⟨.wordUnary .neg _, [a]⟩ => go a (-c) (next (4 * w))
    | some ⟨.wordUnary .not _, [a]⟩ => go a (-c) (next 0 (-c))
    | some ⟨.wordBinary .shl _, [a, b]⟩ => match literal b with
      | some k => if k < w then go a (Linear.wrap w { const := c * (2 ^ k : Nat) }).const (next 0) else next 0
      | none => asTerm
    | some ⟨.wordBinary .mul _, [a, b]⟩ => match literal a, literal b with
      | some k, _ => multiple k b
      | none, some k => multiple k a
      | none, none => asTerm
    | some ⟨.wordBinary .add _, [a, b]⟩ =>
      -- With a factor that has several rows, there would be more of them for each argument.
      if (literal a).isSome || (literal b).isSome || isAlone && (isRoot || size c ≤ 1) then
        go b c (go a c (next ((range a).add w (range b)).2))
      else asTerm
    | _ => asTerm

/-- A term that is shifted. Without a term, it is the number `shift`. -/
structure Row where
  term : Option Nat
  shift : Nat
  range : Range
deriving Inhabited

/-- The rows to add, and those to subtract. A number has the sign with which it is smaller. -/
def rowsOf (words : Words) (w : Nat) (x : Linear) : Array Row × Array Row := Id.run do
  let mut (plus, minus) := (#[], #[])
  for (i, c) in x.terms do
    let (l, h) := words.ranges.getD i (0, w)
    for (shift, sign) in digitsBelow w c do
      let row : Row := { term := some i, shift, range := (min w (l + shift), min w (h + shift)) }
      if sign then plus := plus.push row else minus := minus.push row
  let k := x.const.natAbs % 2 ^ w
  if k != 0 then
    let row : Row := { term := none, shift := k, range := (0, k.log2 + 1) }
    if x.const > 0 then plus := plus.push row else minus := minus.push row
  -- The first sums are narrow.
  let sort (rows : Array Row) : Array Row := rows.qsort fun a b =>
    a.range.2 < b.range.2 || a.range.2 == b.range.2 && a.range.1 < b.range.1
  return (sort plus, sort minus)

/-- The bits of a sum of rows, and about how many gates it needs. -/
def costOf (w : Nat) (rows : Array Row) : Range × Nat :=
  rows.foldl (init := ((0, 0), 0)) fun (sum, cost) r =>
    let (sum, more) := sum.add w r.range
    (sum, cost + more)

end Eremos.Circuit
