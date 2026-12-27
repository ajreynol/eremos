import Eremos.Cover.TextAxioms
import Eremos.Dom
import Eremos.Products
import Eremos.Quantifier
import Eremos.Rules

/-!
# Covers that hold in every model

What an operator means often takes more than rules for the domains of its arguments. These
covers relate a node to other nodes, which `Eremos/Cover/Graph.lean` adds:

* `a = b`, `a ≤ b` or `b ≤ a` is false. If `a = b`, then both hold. So a search that
  splits on comparisons also covers `a ≠ b`.
* Two bit-vectors are equal if `a xor b` is `0`. So a search that splits on a bit of that
  covers `a ≠ b` bit by bit.
* A comparison has a fixed value if the terms of its sides cancel out, as in `x < x + 1`.
* `a mod k` is `a - k * (a div k)`.
* Two bit-vectors are equal if they are the same sum modulo `2 ^ w`.
* Two integers are equal if they are the same polynomial. This is how a product is
  expressed by products of single terms in a fixed order.
* A sum or a product with a constant of bit-vectors is a sum of integers modulo `2 ^ w`.
  This is how linear arithmetic applies to bit-vectors.
* Consecutive bits of a bit-vector are its quotient by a power of two, modulo another one.
* A value of a datatype is what a constructor builds from its fields, or another
  constructor builds it.
* A quantifier is false, or its instance is true.
* A real number `a` is `b * (a / b)`, or `b` is `0`.
* What is known of strings is in `Eremos/Cover/TextAxioms.lean`.

Other covers hold in the models that agree with one that is given (`Known`): a term has the value
that it has there, an application has the one that its table says, and a term of a declared sort
with finitely many values is one of them. A refutation with these is about that model only.
-/

namespace Eremos

/-- What the checker computes about the nodes of a problem. -/
structure Tables where
  sorts : Array (Option Srt)
  linears : Array Linear
  quotients : Array Quotient
  sums : Array Linear
  polynomials : Array Polynomial
  /-- These are only needed for refutations with products of real numbers. -/
  fractions : Thunk (Array Fraction)
  free : Array (List (Nat × Srt))
  /-- The lengths of strings. -/
  lengths : Array (Option Linear)
deriving Inhabited

def Problem.tables (p : Problem) : Tables :=
  let sorts := p.sorts
  let linears := p.linears
  let polynomials := p.polynomials
  { sorts, linears, quotients := p.quotients sorts linears, sums := p.sums linears, polynomials
    fractions := .mk fun _ => p.fractions sorts polynomials, free := p.free, lengths := p.lengths }

/-- The parts of these that the axioms about strings use. -/
def Tables.text (t : Tables) (p : Problem) : Cover.TextTables where
  node := (p.nodes[·]?)
  sort := (t.sorts.getD · none)
  linear i := t.linears.getD i (.term i)
  length := (t.lengths.getD · none)

/-- The problem with more nodes. -/
def Problem.extend (p : Problem) (nodes : Array Node) : Problem :=
  { p with nodes := p.nodes ++ nodes }

namespace Cover

/-- In every model, some term has a value in its domain. -/
abbrev Cover := List (Nat × Dom)

/-- The index of each node. -/
abbrev Index := Std.HashMap Node Nat

/-- The index of a node, if it is there. It does not matter whether `index` is right. -/
def find (p : Problem) (index : Index) (n : Node) : Option Nat :=
  index[n]?.filter fun i => p.nodes[i]? == some n

/-- The lowest bit of a node is `b`. -/
def isBit (b : Bool) (n : Nat) : Nat × Dom := (n, .num .top (if b then ⟨1, 0⟩ else ⟨0, 1⟩))

/-- The number that a node is, if it is a literal other than `0`. -/
def literalAt (p : Problem) (i : Nat) : Option Int :=
  match p.nodes[i]? with
  | some ⟨.int k, []⟩ => if k = 0 then none else some k
  | _ => none

/-- The node `i` equals `value` if the word `overlap` of width `w` is zero. -/
def disjointCovers (p : Problem) (index : Index) (w i : Nat) (overlap value : Option Nat) :
    List Cover :=
  let found := do
    let test ← find p index ⟨.eq, [← overlap, ← find p index ⟨.word w 0, []⟩]⟩
    return (test, ← find p index ⟨.eq, [i, ← value]⟩)
  match found with
  | some (test, e) => [[(test, .bool false), (e, .bool true)]]
  | none => []

/-! ## Fields

Masks, shifts and extraction pick consecutive bits of a bit-vector. That is division by a power of
two, which linear arithmetic knows: `x & 0xf0` is `(x / 16) mod 16 * 16`. -/

/-- The bits of `arg` from `low` on, `width` of them or all, put at `back`. -/
structure Field where
  arg : Nat
  low : Nat
  width : Option Nat
  back : Nat
deriving Repr, Inhabited

/-- The number that a bit-vector of width `w` is, if it is a sum of constants. -/
def constantAt (sums : Array Linear) (w i : Nat) : Option Nat :=
  match sums.getD i (.term i) with
  | ⟨c, []⟩ => some (c % (2 ^ w : Nat)).toNat
  | _ => none

/-- `a & c`, if the bits of `c` that are one are consecutive. -/
def maskOf (w a c : Nat) : Option Field :=
  let l := Bits.lowestOne c
  let n := (c / 2 ^ l).log2 + 1
  if c = (2 ^ n - 1) * 2 ^ l then
    some { arg := a, low := l, width := if w = l + n then none else some n, back := l }
  else none

/-- The field that a node is. -/
def fieldOf (sums : Array Linear) (n : Node) : Option Field :=
  match n with
  | ⟨.wordBinary .and w, [a, b]⟩ =>
    match constantAt sums w b with
    | some c => maskOf w a c
    | none => (constantAt sums w a).bind (maskOf w b)
  | ⟨.wordBinary .lshr w, [a, b]⟩ =>
    match constantAt sums w b with
    | some k => if k < w then some { arg := a, low := k, width := none, back := 0 } else none
    | none => none
  | ⟨.extract h l, [a]⟩ => some { arg := a, low := l, width := some (h + 1 - l), back := 0 }
  | _ => none

/-- A field is what division gives. -/
def fieldCovers (p : Problem) (t : Tables) (index : Index) (i : Nat) (n : Node) : List Cover :=
  let find := find p index
  let equation := do
    let f ← fieldOf t.sums n
    let x ← find ⟨.wordToInt, [f.arg]⟩
    let q ← find ⟨.div (2 ^ f.low : Nat), [x]⟩
    let rest := match f.width with
      | some n => find ⟨.mod (2 ^ n : Nat), [q]⟩
      | none => some q
    let r ← rest
    let t ← find ⟨.mul, [← find ⟨.int (2 ^ f.back : Nat), []⟩, r]⟩
    find ⟨.eq, [← find ⟨.wordToInt, [i]⟩, t]⟩
  match equation with
  | some e => [[(e, .bool true)]]
  | none => []

/-- The covers that hold because of what one node means. -/
def axiomsOf (p : Problem) (t : Tables) (index : Index) (i : Nat) (n : Node) : List Cover :=
  let find := find p index
  match n with
  | ⟨.eq, [a, b]⟩ =>
    (match find ⟨.le, [a, b]⟩, find ⟨.le, [b, a]⟩ with
    | some j, some k =>
      [[(i, .bool true), (j, .bool false), (k, .bool false)],
        [(j, .bool true), (i, .bool false)], [(k, .bool true), (i, .bool false)]]
    | _, _ => []) ++
    (match find ⟨.realLe, [a, b]⟩, find ⟨.realLe, [b, a]⟩ with
    | some j, some k =>
      [[(i, .bool true), (j, .bool false), (k, .bool false)],
        [(j, .bool true), (i, .bool false)], [(k, .bool true), (i, .bool false)]]
    | _, _ => []) ++
    (if t.sorts.getD a none = some .real ∧ (realDifference a b).terms = [] then
      [[(i, .bool ((realDifference a b).const = 0))]] else []) ++
    (match find ⟨.wordLt, [a, b]⟩, find ⟨.wordLt, [b, a]⟩ with
    | some j, some k =>
      [[(i, .bool true), (j, .bool true), (k, .bool true)],
        [(j, .bool false), (i, .bool false)], [(k, .bool false), (i, .bool false)]]
    | _, _ => []) ++
    (match t.sorts.getD a none with
    | some (.word w) => match find ⟨.wordBinary .xor w, [a, b]⟩ with
      | some j => [[(i, .bool true), (j, .num (.atLeast 1))], [(i, .bool false), (j, .num (.point 0))]]
      | none => []
    | _ => []) ++
    (match t.sorts.getD a none with
    | some (.word w) =>
      let x := ((t.sums.getD a (.term a)).sub (t.sums.getD b (.term b))).wrap w
      if x = {} then [[(i, .bool true)]]
      else if x.terms = [] ∧ x.const % (2 ^ w : Nat) ≠ 0 then [[(i, .bool false)]]
      else []
    | _ => []) ++
    (match p.nodes[a]?, p.nodes[b]? with
    | some ⟨.wordToInt, [x]⟩, some ⟨.mod m, [s]⟩ =>
      match t.sorts.getD x none with
      | some (.word w) =>
        if m = (2 ^ w : Nat) ∧ t.linears.getD s (.term s) = t.sums.getD x (.term x) then
          [[(i, .bool true)]]
        else []
      | _ => []
    | _, _ => []) ++
    (if t.sorts.getD a none = some .int ∧ t.sorts.getD b none = some .int ∧
        t.polynomials.getD a (.term a) = t.polynomials.getD b (.term b) then [[(i, .bool true)]]
      else if t.sorts.getD a none = some .int ∧ (difference a b).terms = [] ∧
        (difference a b).const ≠ 0 then [[(i, .bool false)]]
      else []) ++
    (match p.nodes[b]? with
    | some ⟨.construct d c, args⟩ =>
      if args.zipIdx.all fun (x, k) => p.nodes[x]? == some ⟨.select d c k, [a]⟩ then
        [[(i, .bool true), (a, .oneOf d.size (Bits.diff (Bits.mask d.size) (2 ^ c)))]]
      else []
    | _ => [])
  | ⟨.le, [a, b]⟩ =>
    if (difference a b).terms = [] then [[(i, .bool (0 ≤ (difference a b).const))]] else []
  | ⟨.realLe, [a, b]⟩ =>
    if (realDifference a b).terms = [] then [[(i, .bool (0 ≤ (realDifference a b).const))]] else []
  | ⟨.wordLt, [a, b]⟩ =>
    if (difference a b).terms = [] then [[(i, .bool (0 < (difference a b).const))]] else []
  -- `(a | b) + (a & b) = a + b`, and `(a ^ b) + 2 * (a & b) = a + b`.
  | ⟨.wordBinary .or w, [a, b]⟩ =>
    let sum := do
      let u ← find ⟨.wordBinary .add w, [i, ← find ⟨.wordBinary .and w, [a, b]⟩]⟩
      find ⟨.eq, [u, ← find ⟨.wordBinary .add w, [a, b]⟩]⟩
    match sum with
    | some e => [[(e, .bool true)]]
    | none => []
  | ⟨.wordBinary .xor w, [a, b]⟩ =>
    let sum := do
      let n ← find ⟨.wordBinary .and w, [a, b]⟩
      let u ← find ⟨.wordBinary .add w, [i, ← find ⟨.wordBinary .add w, [n, n]⟩]⟩
      find ⟨.eq, [u, ← find ⟨.wordBinary .add w, [a, b]⟩]⟩
    match sum with
    | some e => [[(e, .bool true)]]
    | none => []
  -- `a + b = a | b` if no bit is one in both, and `a - c = a & ~c` if no bit is only one in `c`.
  | ⟨.wordBinary .add w, [a, b]⟩ =>
    disjointCovers p index w i (find ⟨.wordBinary .and w, [a, b]⟩)
        (find ⟨.wordBinary .or w, [a, b]⟩) ++
      match p.nodes[b]? with
      | some ⟨.wordUnary .neg v, [c]⟩ =>
        if v = w then
          disjointCovers p index w i
            (do find ⟨.wordBinary .and w, [c, ← find ⟨.wordUnary .not w, [a]⟩]⟩)
            (do find ⟨.wordBinary .and w, [a, ← find ⟨.wordUnary .not w, [c]⟩]⟩)
        else []
      | _ => []
  -- The lowest and the highest bit that is one is one, if there is any.
  | ⟨.wordUnary .lowest w, [a]⟩ | ⟨.wordUnary .highest w, [a]⟩ =>
    match find ⟨.wordBinary .lshr w, [a, i]⟩ with
    | some n => [[(a, .num (.point 0)), isBit true n]]
    | none => []
  | ⟨.mod k, [a]⟩ =>
    let sum := do
      let u ← find ⟨.mul, [← find ⟨.int (-k), []⟩, ← find ⟨.div k, [a]⟩]⟩
      find ⟨.eq, [i, ← find ⟨.add, [a, u]⟩]⟩
    match sum with
    | some e => [[(e, .bool true)]]
    | none => []
  -- Below, `b` is `0`, or `a = b * q + r` with `0 ≤ r < |b|`. Each fact about `b` is about one
  -- side of `0`, so that its opposite is a domain too.
  | ⟨.quotient, [a, b]⟩ =>
    match literalAt p b with
    | some k => equation (find ⟨.div k, [a]⟩)
    | none =>
      let sum := do
        let t ← find ⟨.add, [← find ⟨.mul, [b, i]⟩, ← find ⟨.remainder, [a, b]⟩]⟩
        find ⟨.eq, [a, t]⟩
      match sum with
      | some e => [[(b, .num (.atMost 0)), (e, .bool true)], [(b, .num (.atLeast 0)), (e, .bool true)]]
      | none => []
  -- `b` is `0`, or `a = b * (a / b)`.
  | ⟨.realDiv, [a, b]⟩ =>
    match do find ⟨.eq, [a, ← find ⟨.realMul, [b, i]⟩]⟩ with
    | some e =>
      [[(b, .real ⟨none, some { value := 0 }⟩), (e, .bool true)],
        [(b, .real ⟨some { value := 0 }, none⟩), (e, .bool true)]]
    | none => []
  | ⟨.distinct, args⟩ =>
    -- Two of the terms are equal if they are not distinct. That needs an equation for each pair.
    match (pairsOf args).mapM fun (a, b) => find ⟨.eq, [a, b]⟩ <|> find ⟨.eq, [b, a]⟩ with
    | some equations => [(i, .bool true) :: equations.map ((·, .bool true))]
    | none => []
  | ⟨.remainder, [a, b]⟩ =>
    match literalAt p b with
    | some k => equation (find ⟨.mod k, [a]⟩)
    | none =>
      [[(b, .num (.atMost 0)), (i, .num (.atLeast 0))],
        [(b, .num (.atLeast 0)), (i, .num (.atLeast 0))]] ++
      (match find ⟨.le, [b, i]⟩ with
      | some j => [[(b, .num (.atMost 0)), (j, .bool false)]]
      | none => []) ++
      (match do find ⟨.le, [← find ⟨.int 0, []⟩, ← find ⟨.add, [b, i]⟩]⟩ with
      | some j => [[(b, .num (.atLeast 0)), (j, .bool false)]]
      | none => [])
  | n => fieldCovers p t index i n
where
  /-- What the second number is more than the first. -/
  difference (a b : Nat) : Linear :=
    (t.linears.getD b (.term b)).sub (t.linears.getD a (.term a))
  /-- A positive multiple of `b - a` for real numbers. -/
  realDifference (a b : Nat) : Linear :=
    ((t.quotients.getD b (.term b)).add ((t.quotients.getD a (.term a)).scale (-1))).sum
  /-- The node equals another one, if there is a node that says so. -/
  equation (other : Option Nat) : List Cover :=
    match other.bind fun j => find p index ⟨.eq, [i, j]⟩ with
    | some e => [[(e, .bool true)]]
    | none => []

/-! ## Bits at a position

Bit `j` of a bit-vector `u` is the lowest bit of `u >> j`, where `j` can be any term. So what an
operator does to its bits is a cover about such nodes, for all positions at once. Positions are
numbers, which linear arithmetic compares. -/

/-- A fact about the bit of a node, and nodes that the covers about it are made of. -/
inductive Position where
  /-- What the bit is that the node `n` stands for, from the bits of the arguments. -/
  | bit (n : Nat) (parts : List Nat)
  /-- All bits below the lowest one are zero: `lt` says that the position of `n` is below `c`. -/
  | below (n c lt : Nat)
  /-- All bits above the highest one are zero: `lt` says that the position of `n` is above `c`. -/
  | above (n c lt : Nat)
  /-- The bits of `a` and `b` at the highest position at which they differ say whether `a < b`. -/
  | order (lt n m : Nat)
  /-- The nodes `n` and `m` stand for the same bit if the equation `e` holds. -/
  | agree (n m e : Nat)
deriving Repr, Inhabited, BEq

/-- The width, the bit-vector and the position, if the node stands for a bit. -/
def bitAt (p : Problem) (n : Nat) : Option (Nat × Nat × Nat) :=
  match p.nodes[n]? with
  | some ⟨.wordBinary .lshr w, [u, j]⟩ => some (w, u, j)
  | _ => none

/-- The positions from `l` to `h - 1` at which the bits of `c` are all `b`. -/
def isRun (c l h : Nat) (b : Bool) : Bool :=
  (c / 2 ^ l) % 2 ^ (h - l) == if b then 2 ^ (h - l) - 1 else 0

/-- Where the bits of a number change. -/
def runs (w c : Nat) : List (Nat × Nat × Bool) :=
  let start : List (Nat × Nat × Bool) × Nat := ([], 0)
  let go := (List.range w).foldl (init := start) fun (found, l) k =>
    let b := c.testBit k
    if k + 1 < w && c.testBit (k + 1) == b then (found, l) else ((l, k + 1, b) :: found, k + 1)
  go.1

def constantCovers (w c n j : Nat) : List Cover :=
  ((runs w c).filter fun (l, h, b) => l < h && isRun c l h b).map fun (l, h, b) =>
    isBit b n :: (if l = 0 then [] else [(j, .num (.atMost (l - 1 : Nat)))]) ++
      (if !b ∧ w ≤ h then [] else [(j, .num (.atLeast h))])

/-- The covers that say what the bit is that the node `n` stands for. -/
def bitCovers (p : Problem) (t : Tables) (n : Nat) (parts : List Nat) : List Cover :=
  match bitAt p n with
  | none => []
  | some (w, u, j) =>
    let sum (a : Nat) : Linear := t.sums.getD a (.term a)
    -- The number `a` is `x` modulo `2 ^ w`.
    let equals (a : Nat) (x : Linear) : Bool := ((sum a).sub x).wrap w = {}
    let less (lt a b : Nat) : Bool := p.nodes[lt]? == some ⟨.wordLt, [a, b]⟩
    let literal (k : Nat) : Option Nat :=
      let x := t.linears.getD k (.term k)
      if x.terms = [] ∧ 0 ≤ x.const then some x.const.toNat else none
    -- It is the bit of `x` if `lt` has the value `b`, and else zero.
    let guarded (lt : Nat) (b : Bool) (x : Nat) : List Cover :=
      [[(lt, .bool !b), isBit false n, isBit true x], [(lt, .bool b), isBit false n],
        [(lt, .bool !b), isBit true n, isBit false x]]
    match literal u, p.nodes[u]?, parts with
    | some c, _, [] => constantCovers w c n j
    | _, some ⟨.wordBinary .and _, [a, b]⟩, [x, y] =>
      if bitAt p x = some (w, a, j) ∧ bitAt p y = some (w, b, j) then
        [[isBit false n, isBit true x], [isBit false n, isBit true y],
          [isBit true n, isBit false x, isBit false y]]
      else []
    | _, some ⟨.wordBinary .or _, [a, b]⟩, [x, y] =>
      if bitAt p x = some (w, a, j) ∧ bitAt p y = some (w, b, j) then
        [[isBit true n, isBit false x], [isBit true n, isBit false y],
          [isBit false n, isBit true x, isBit true y]]
      else []
    | _, some ⟨.wordBinary .xor _, [a, b]⟩, [x, y] =>
      if bitAt p x = some (w, a, j) ∧ bitAt p y = some (w, b, j) then
        [[isBit true n, isBit false x, isBit true y], [isBit true n, isBit true x, isBit false y],
          [isBit false n, isBit true x, isBit true y],
          [isBit false n, isBit false x, isBit false y]]
      else []
    | _, some ⟨.ite, [c, a, b]⟩, [x, y] =>
      if bitAt p x = some (w, a, j) ∧ bitAt p y = some (w, b, j) then
        [[(c, .bool false), isBit false n, isBit true x],
          [(c, .bool false), isBit true n, isBit false x],
          [(c, .bool true), isBit false n, isBit true y],
          [(c, .bool true), isBit true n, isBit false y]]
      else []
    | _, some ⟨.wordBinary .shl _, [a, o]⟩, [x, lt] =>
      match bitAt p x with
      | some (w', a', d) =>
        if w' = w ∧ a' = a ∧ equals d ((sum j).sub (sum o)) ∧ less lt j o then
          -- A position from the width on has no bit.
          [[(lt, .bool true), isBit false n, isBit true x], [(lt, .bool false), isBit false n],
            [(lt, .bool true), isBit true n, isBit false x, (j, .num (.atLeast w))]]
        else []
      | none => []
    | _, some ⟨.wordBinary .lshr _, [a, o]⟩, [x, lt] =>
      match bitAt p x with
      | some (w', a', d) =>
        -- The sum of the positions is too large if it is less than one of them.
        if w' = w ∧ a' = a ∧ equals d ((sum j).add (sum o)) ∧ less lt d j then
          guarded lt false x
        else []
      | none => []
    | _, some ⟨.wordBinary .urem _, [a, m]⟩, [x, lt, k] =>
      match literal m, literal k with
      | some m, some k' =>
        if m = 2 ^ k' ∧ bitAt p x = some (w, a, j) ∧ less lt j k then guarded lt true x else []
      | _, _ => []
    | _, some ⟨.wordBinary .udiv _, [a, m]⟩, [x, lt, k] =>
      match literal m, literal k, bitAt p x with
      | some m, some k', some (w', a', d) =>
        if m = 2 ^ k' ∧ w' = w ∧ a' = a ∧ equals d ((sum j).add { const := k' }) ∧
            less lt d j then
          guarded lt false x
        else []
      | _, _, _ => []
    | _, _, [x] =>
      match bitAt p x with
      | some (w', a, j') =>
        if w' = w ∧ j' = j ∧ equals u (({ const := -1 } : Linear).sub (sum a)) then
          [[isBit false n, isBit false x], [isBit true n, isBit true x, (j, .num (.atLeast w))]]
        else []
      | none => []
    | _, _, [x, lt, k] =>
      match literal k, bitAt p x with
      | some k', some (w', a, d) =>
        if k' < w ∧ w' = w ∧ equals u ((sum a).scale (2 ^ k' : Nat)) ∧
            equals d ((sum j).sub { const := k' }) ∧ less lt j k then
          [[(lt, .bool true), isBit false n, isBit true x], [(lt, .bool false), isBit false n],
            [(lt, .bool true), isBit true n, isBit false x, (j, .num (.atLeast w))]]
        else []
      | _, _ => []
    | _, _, [x, c, lt, gt] =>
      match bitAt p x with
      | some (w', a, j') =>
        if w' = w ∧ j' = j ∧ p.nodes[c]? = some ⟨.wordUnary .lowest w, [a]⟩ ∧
            less lt j c ∧ less gt c j then
          if equals u ((sum a).sub { const := 1 }) then
            [[(lt, .bool false), isBit true n], [(lt, .bool true), (gt, .bool true), isBit false n],
              [(gt, .bool false), isBit false n, isBit true x],
              [(gt, .bool false), isBit true n, isBit false x]]
          else if equals u ((sum a).scale (-1)) then
            [[(lt, .bool false), isBit false n],
              [(lt, .bool true), (gt, .bool true), isBit true n, (j, .num (.atLeast w))],
              [(gt, .bool false), isBit false n, isBit false x],
              [(gt, .bool false), isBit true n, isBit true x, (j, .num (.atLeast w))]]
          else []
        else []
      | none => []
    | _, _, _ => []

def Position.covers (p : Problem) (t : Tables) : Position → List Cover
  | .bit n parts => bitCovers p t n parts
  | .below n c lt =>
    match bitAt p n with
    | some (w, u, j) =>
      if p.nodes[c]? = some ⟨.wordUnary .lowest w, [u]⟩ ∧
          p.nodes[lt]? = some ⟨.wordLt, [j, c]⟩ then
        [[(lt, .bool false), isBit false n]]
      else []
    | none => []
  | .above n c lt =>
    match bitAt p n with
    | some (w, u, j) =>
      if p.nodes[c]? = some ⟨.wordUnary .highest w, [u]⟩ ∧
          p.nodes[lt]? = some ⟨.wordLt, [c, j]⟩ then
        [[(lt, .bool false), isBit false n]]
      else []
    | none => []
  | .order lt n m =>
    match bitAt p n, bitAt p m with
    | some (w, a, c), some (w', b, c') =>
      match p.nodes[c]? with
      | some ⟨.wordUnary .highest v, [z]⟩ =>
        if w = w' ∧ c = c' ∧ v = w ∧ p.nodes[z]? = some ⟨.wordBinary .xor w, [a, b]⟩ ∧
            p.nodes[lt]? = some ⟨.wordLt, [a, b]⟩ then
          [[(lt, .bool false), isBit true m], [(lt, .bool false), isBit false n],
            [(lt, .bool true), isBit true n, (z, .num (.point 0))],
            [(lt, .bool true), isBit false m, (z, .num (.point 0))]]
        else []
      | _ => []
    | _, _ => []
  | .agree n m e =>
    match bitAt p n, bitAt p m with
    | some (w, u, j), some (w', v, k) =>
      let same (a b : Nat) : Bool :=
        a == b || p.nodes[e]? == some ⟨.eq, [a, b]⟩ || p.nodes[e]? == some ⟨.eq, [b, a]⟩
      if w = w' ∧ same u v ∧ same j k then
        [[isBit false n, isBit true m, (e, .bool false)],
          [isBit true n, isBit false m, (e, .bool false)]]
      else []
    | _, _ => []

/-! ## Equations of bit-vectors together -/

/-- The difference between the sides of an equation of bit-vectors of width `w`. -/
def lineAt (p : Problem) (t : Tables) (w i : Nat) : Option Linear :=
  match p.nodes[i]? with
  | some ⟨.eq, [a, b]⟩ =>
    if t.sorts.getD a none = some (.word w) then
      some ((t.sums.getD a (.term a)).sub (t.sums.getD b (.term b)))
    else none
  | _ => none

/-- The sum of the lines of some equations, each times a number. -/
def combined (p : Problem) (t : Tables) (w : Nat) : List (Nat × Int) → Option Linear
  | [] => some {}
  | (i, k) :: rest => do some (((← lineAt p t w i).scale k).add (← combined p t w rest))

/-- The equation `e` holds if the others do, or it does not, because of what it says modulo
`2 ^ w` without a multiple of each of them. -/
def combineCovers (p : Problem) (t : Tables) (w e : Nat) (others : List (Nat × Int)) :
    List Cover :=
  match lineAt p t w e, combined p t w others with
  | some x, some y =>
    let rest := (x.sub y).wrap w
    let fails := others.map fun (i, _) => (i, Dom.bool false)
    if rest = {} then [(e, .bool true) :: fails]
    else if rest.terms = [] ∧ rest.const % (2 ^ w : Nat) ≠ 0 then [(e, .bool false) :: fails]
    else []
  | _, _ => []

/-! ## Models that are given

A refutation can also be about the models that agree with a given one. It shows that a quantifier
is true in that: there are no values for which the body is false. -/

/-- What is known of the models that a refutation is about, unless it is about all. -/
structure Known where
  model : Model
  /-- The values of the nodes in it, where they can be computed. -/
  values : Array (Option Val)
deriving Inhabited

namespace Known

def value (k : Known) (i : Nat) : Option Val := k.values.getD i none

/-- The node `e` is an equation between `a` and a node with the value `v`. -/
def isValue (k : Known) (p : Problem) (a : Nat) (v : Val) (e : Nat) : Bool :=
  match p.nodes[e]? with
  | some ⟨.eq, [b, y]⟩ => b == a && k.value y == some v
  | _ => false

/-- The node `r` says that all these nodes have these values. -/
def areValues (k : Known) (p : Problem) : List (Nat × Val) → Nat → Bool
  | [], _ => false
  | [(a, v)], r => k.isValue p a v r
  | (a, v) :: rest, r => match p.nodes[r]? with
    | some ⟨.and, [x, y]⟩ => k.isValue p a v x && k.areValues p rest y
    | _ => false

/-- The arguments whose values are not known to be those of a row, with the values there. -/
def open_ (k : Known) (args : List Nat) (key : List Val) : List (Nat × Val) :=
  (args.zip key).filter fun (a, v) => k.value a != some v

/-- The function whose value the equation `e` is about, its arguments, and the value. -/
def call (k : Known) (p : Problem) (e : Nat) : Option (Symbol × List Nat × Val) :=
  match p.nodes[e]? with
  | some ⟨.eq, [i, y]⟩ => match p.nodes[i]?, k.value y with
    | some ⟨.apply f ps s, args⟩, some v => some (⟨f, ps, s⟩, args, v)
    | _, _ => none
  | _ => none

/-- The value of the array or set that the equation `e` reads, the index, and the element that it says is
there. -/
def entry (k : Known) (p : Problem) (e : Nat) : Option (Val × Nat × Val) :=
  match p.nodes[e]? with
  | some ⟨.eq, [i, y]⟩ => match p.nodes[i]?, k.value y with
    | some ⟨.read, [a, j]⟩, some v => (k.value a).map (·, j, v)
    | some ⟨.member, [a, j]⟩, some v => match k.value a with
      | some (.set u) => some (u, j, v)
      | _ => none
    | _, _ => none
  | _ => none

end Known

/-! ## Arrays and sets -/

/-- The node `r` reads an element where `e` was written. -/
def isWritten (p : Problem) (r e : Nat) : Bool :=
  match p.nodes[r]? with
  | some ⟨.read, [w, i]⟩ => match p.nodes[w]? with
    | some ⟨.write, [_, j, x]⟩ => i == j && x == e
    | _ => false
  | _ => false

/-- The node `r` reads an element where something was written, and `s` reads it before that. Both
are the same unless `c` holds. -/
def isKept (p : Problem) (c r s : Nat) : Bool :=
  match p.nodes[c]?, p.nodes[r]?, p.nodes[s]? with
  | some ⟨.eq, [x, y]⟩, some ⟨.read, [w, j]⟩, some ⟨.read, [a, k]⟩ => match p.nodes[w]? with
    | some ⟨.write, [b, i, _]⟩ => a == b && j == k && (x == i && y == j || x == j && y == i)
    | _ => false
  | _, _, _ => false

/-- The nodes `r` and `s` read the arrays `a` and `b` where these are different, if they are. For sets,
they say whether some value is in them. -/
def isDifference (p : Problem) (a b r s : Nat) : Bool :=
  match p.nodes[r]?, p.nodes[s]? with
  | some ⟨.read, [x, d]⟩, some ⟨.read, [y, e]⟩ =>
    x == a && y == b && d == e && p.nodes[d]? == some ⟨.difference, [a, b]⟩
  | some ⟨.member, [x, d]⟩, some ⟨.member, [y, e]⟩ =>
    x == a && y == b && d == e && p.nodes[d]? == some ⟨.difference, [a, b]⟩
  | _, _ => false

/-- What `m` is, whether something is in the result of an operator on sets, if `x` and `y` are whether it
is in the arguments. -/
def _root_.Eremos.SetOp.covers (m x y : Nat) : SetOp → List Cover
  | .union => [[(m, .bool false), (x, .bool true), (y, .bool true)], [(m, .bool true), (x, .bool false)],
    [(m, .bool true), (y, .bool false)]]
  | .inter => [[(m, .bool true), (x, .bool false), (y, .bool false)], [(m, .bool false), (x, .bool true)],
    [(m, .bool false), (y, .bool true)]]
  | .minus => [[(m, .bool true), (x, .bool false), (y, .bool true)], [(m, .bool false), (x, .bool true)],
    [(m, .bool false), (y, .bool false)]]

/-- Two nodes have the same truth value. -/
def sameTruth (i j : Nat) : List Cover :=
  [[(i, .bool false), (j, .bool true)], [(i, .bool true), (j, .bool false)]]

/-- What the node `m` is, which says whether something is in the set that an operator gives. -/
def memberCovers (p : Problem) (m : Nat) (parts : List Nat) : List Cover :=
  match p.nodes[m]? with
  | some ⟨.member, [u, j]⟩ => match p.nodes[u]?, parts with
    | some ⟨.emptySet _, _⟩, [] => [[(m, .bool false)]]
    | some ⟨.singleton, [y]⟩, [] => if y = j then [[(m, .bool true)]] else []
    | some ⟨.singleton, [y]⟩, [e] =>
      if p.nodes[e]? = some ⟨.eq, [j, y]⟩ ∨ p.nodes[e]? = some ⟨.eq, [y, j]⟩ then sameTruth m e else []
    | some ⟨.setOp f, [a, b]⟩, [x, y] =>
      if p.nodes[x]? = some ⟨.member, [a, j]⟩ ∧ p.nodes[y]? = some ⟨.member, [b, j]⟩ then f.covers m x y
      else []
    | _, _ => []
  | _ => []

/-- The node `u` is the set that only has some value at which `a` differs from the empty set. -/
def isPicked (p : Problem) (a u : Nat) : Bool :=
  match p.nodes[u]? with
  | some ⟨.singleton, [d]⟩ => match p.nodes[d]? with
    | some ⟨.difference, [b, z]⟩ => b == a && match p.nodes[z]? with
      | some ⟨.emptySet _, _⟩ => true
      | _ => false
    | _ => false
  | _ => false

/-- What is known of the elements of arrays and sets. -/
inductive Element where
  /-- The equation `q` says that an array has the element that was written. -/
  | written (q : Nat)
  /-- The node `o` says that the element is as before, or that something was written there. -/
  | kept (o : Nat)
  /-- The arrays in the equation `e` are equal, or the elements in the equation `q` are not. -/
  | difference (e q : Nat)
  /-- The node `m` says whether something is in a set that an operator gives. That depends on the
  nodes `parts`: whether it is in the arguments, or whether it is the one element. -/
  | member (m : Nat) (parts : List Nat)
  /-- The node `i` says that a set has one element, and `e` that it is the set that only has a certain
  element of it. -/
  | single (i e : Nat)
deriving Repr, Inhabited

def Element.covers (p : Problem) : Element → List Cover
  | .written q => match p.nodes[q]? with
    | some ⟨.eq, [r, e]⟩ => if isWritten p r e then [[(q, .bool true)]] else []
    | _ => []
  | .kept o => match p.nodes[o]? with
    | some ⟨.or, [q, c]⟩ => match p.nodes[q]? with
      | some ⟨.eq, [r, s]⟩ => if isKept p c r s then [[(o, .bool true)]] else []
      | _ => []
    | _ => []
  | .difference e q => match p.nodes[e]?, p.nodes[q]? with
    | some ⟨.eq, [a, b]⟩, some ⟨.eq, [r, s]⟩ =>
      if isDifference p a b r s then [[(e, .bool true), (q, .bool false)]] else []
    | _, _ => []
  | .member m parts => memberCovers p m parts
  | .single i e => match p.nodes[i]?, p.nodes[e]? with
    | some ⟨.isSingleton _, [a]⟩, some ⟨.eq, [b, u]⟩ =>
      if a = b ∧ isPicked p a u then sameTruth i e else []
    | _, _ => []

/-- Why a cover holds. -/
inductive Axiom where
  /-- What the node with this index means. -/
  | node (i : Nat)
  | instance (i : Instance)
  /-- What is known of a bit at a position. -/
  | position (b : Position)
  /-- What equations of bit-vectors of width `w` say together about the equation `e`. -/
  | combine (w e : Nat) (others : List (Nat × Int))
  | element (e : Element)
  /-- The value of a node in the model that is given. -/
  | value (i : Nat)
  /-- A function has the value of a row there if its arguments are those, which `r` says. The
  equation `e` says what the function is. -/
  | row (e r : Nat) (key : List Val)
  /-- It has the value for all other arguments if they are not those of a row. -/
  | default (e : Nat) (rows : List (Nat × List Val))
  /-- An array has the element that the equation `e` says, if the index is the one that `r` says. -/
  | entry (e r : Nat) (index : Val)
  /-- It has that element at all indices that are not one of those. -/
  | elsewhere (e : Nat) (rows : List (Nat × Val))
  /-- The node `i` has one of the values of its declared sort, which the equations say. -/
  | finite (i : Nat) (equations : List Nat)
  /-- What is known of strings. The nodes `atoms` compare integers. -/
  | text (a : TextAxiom) (atoms : List Nat)
deriving Repr, Inhabited

/-- The covers that hold in the models that agree with the given one. -/
def Known.covers (k : Known) (p : Problem) (sorts : Array (Option Srt)) : Axiom → List Cover
  | .value i => match (k.value i).bind Val.dom with
    | some d => [[(i, d)]]
    | none => []
  | .row e r key => match k.call p e with
    | some (f, args, v) =>
      if args.length = key.length ∧ k.areValues p (k.open_ args key) r ∧
          (k.model.tables[f]?).bind (·.rows[key]?) = some v then
        [[(r, .bool false), (e, .bool true)]]
      else []
    | none => []
  | .default e rows => match k.call p e with
    | some (f, args, v) => match k.model.tables[f]? with
      | some t =>
        let differ (key : List Val) : Bool := (args.zip key).any fun (a, v) =>
          (k.value a).any (· != v)
        if t.default = v ∧
            (rows.all fun (r, key) => args.length = key.length ∧
              k.areValues p (k.open_ args key) r) ∧
            (t.rows.toList.all fun (key, u) =>
              u = v ∨ key.length ≠ args.length ∨ differ key ∨ rows.any (·.2 = key)) then
          [rows.map (fun (r, _) => (r, .bool true)) ++ [(e, .bool true)]]
        else []
      | none => []
    | none => []
  | .entry e r index => match k.entry p e with
    | some (u, j, v) =>
      if k.isValue p j index r ∧ u.read index = some v then
        [[(r, .bool false), (e, .bool true)]]
      else []
    | none => []
  | .elsewhere e rows => match k.entry p e with
    | some (u, j, v) =>
      if u.base = some v ∧ (rows.all fun (r, i) => k.isValue p j i r) ∧
          (u.entries.all fun (i, x) =>
            x = v ∨ (k.value j).any (· ≠ i) ∨ rows.any (·.2 = i)) then
        [rows.map (fun (r, _) => (r, .bool true)) ++ [(e, .bool true)]]
      else []
    | none => []
  | .finite i equations => match sorts.getD i none with
    | some (.declared s) => match k.model.sizes[s]? with
      | some n =>
        if (List.range n).all fun j => equations.any (k.isValue p i (.element s j)) then
          [equations.map ((·, .bool true))]
        else []
      | none => []
    | _ => []
  | _ => []

def Axiom.covers (p : Problem) (t : Tables) (index : Index) (known : Option Known) :
    Axiom → List Cover
  | .node i => match p.nodes[i]? with
    | some n => axiomsOf p t index i n
    | none => []
  | .position b => b.covers p t
  | .combine w e others => combineCovers p t w e others
  | .element e => e.covers p
  | .instance i => (i.covers p t.sorts t.free).map (·.map fun (j, b) => (j, .bool b))
  | .text a atoms => a.covers (t.text p) atoms
  | a => match known with
    | some k => k.covers p t.sorts a
    | none => []

end Cover

end Eremos
