import Eremos.Cover.Check
import Eremos.Polynomial

/-!
# Terms and covers to start from

The engine may talk about terms that the problem does not have. `extend` adds them as
new nodes, which changes nothing about the old ones. `axioms` gives covers that hold in
every model, and that relate the new terms to the old ones:

* `a = b`, `a ≤ b` or `b ≤ a` is false. If `a = b`, then both hold. So a search that
  splits on comparisons also covers `a ≠ b`.
* `a mod k` is `a - k * (a div k)`.
* Two integers are equal if they are the same polynomial. This is how a product is
  expressed by products of single terms in a fixed order.
* A sum or a product with a constant of bit-vectors is a sum of integers modulo `2 ^ w`.
  This is how linear arithmetic applies to bit-vectors.
-/

namespace Eremos.Cover

/-- The index of each node. -/
abbrev Index := Std.HashMap Node Nat

/-- Nodes to add, and where to find each. -/
structure Extension where
  size : Nat
  nodes : Array Node := #[]
  index : Index
  /-- A node for each product of terms that has one. -/
  products : Std.HashMap Monomial Nat := {}

def Extension.add (e : Extension) (n : Node) : Nat × Extension :=
  match e.index[n]? with
  | some i => (i, e)
  | none =>
    let i := e.size + e.nodes.size
    (i, { e with nodes := e.nodes.push n, index := e.index.insert n i })

/-- Add an expression as a term of integers. -/
def Extension.addLinear (e : Extension) (sorts : Array (Option Srt)) (x : Linear) :
    Nat × Extension := Id.run do
  let mut (sum, e) := e.add ⟨.int x.const, []⟩
  for (t, c) in x.terms do
    let (n, e') := if sorts.getD t none matches some (.word _) then e.add ⟨.wordToInt, [t]⟩
      else (t, e)
    let (k, e') := e'.add ⟨.int c, []⟩
    let (m, e') := if c == 1 then (n, e') else e'.add ⟨.mul, [k, n]⟩
    let (s, e') := if x.const == 0 && sum == (e'.index[(⟨.int 0, []⟩ : Node)]?).getD 0 then (m, e')
      else e'.add ⟨.add, [sum, m]⟩
    (sum, e) := (s, e')
  return (sum, e)

/-- Add a product of terms, unless there is one in any order. -/
def Extension.addMonomial (e : Extension) : Monomial → Nat × Extension
  | [] => e.add ⟨.int 1, []⟩
  | t :: ts => Id.run do
    let mut e := e
    let mut product := t
    let mut m := [t]
    for t in ts do
      m := m ++ [t]
      match e.products[m]? with
      | some i => product := i
      | none =>
        let (i, e') := e.add ⟨.mul, [product, t]⟩
        product := i
        e := { e' with products := e'.products.insert m i }
    return (product, e)

/-- Add a polynomial as a sum of products, and say that the node `i` equals it. -/
def Extension.addPolynomial (e : Extension) (i : Nat) (x : Polynomial) : Extension := Id.run do
  let mut e := e
  let mut sum : Linear := {}
  for (m, c) in x do
    if m.isEmpty then sum := sum.add { const := c }
    else
      let (t, e') := e.addMonomial m
      e := e'
      sum := sum.add ((Linear.term t).scale c)
  if sum == .term i then return e
  let (s, e') := e.addLinear #[] sum
  return (e'.add ⟨.eq, [i, s]⟩).2

/-- Whether a node is a sum of its arguments modulo `2 ^ w`. -/
def isSum : Op → Bool
  | .wordUnary _ _ | .wordBinary .add _ | .wordBinary .mul _ | .wordBinary .shl _ => true
  | _ => false

/-- Add `a mod k`, with the terms that its axiom needs. -/
def Extension.addMod (e : Extension) (k : Int) (a : Nat) : Nat × Extension :=
  let (r, e) := e.add ⟨.mod k, [a]⟩
  let (q, e) := e.add ⟨.div k, [a]⟩
  let (m, e) := e.add ⟨.int (-k), []⟩
  let (t, e) := e.add ⟨.mul, [m, q]⟩
  let (d, e) := e.add ⟨.add, [a, t]⟩
  (r, (e.add ⟨.eq, [r, d]⟩).2)

/-- The terms that `axioms` needs for a problem. -/
def extension (p : Problem) : Extension :=
  let sorts := p.sorts
  let linears := p.linears
  let sums := p.sums linears
  let polynomials := p.polynomials
  -- Whether a node is used by something that is not a sum.
  let used := p.nodes.foldl (init := Array.replicate p.nodes.size false) fun used n =>
    if isSum n.op then used else n.args.foldl (·.set! · true) used
  let index := Nat.fold p.nodes.size (init := (∅ : Index)) fun i _ index =>
    index.insertIfNew p.nodes[i] i
  let products := Nat.fold p.nodes.size (init := (∅ : Std.HashMap Monomial Nat)) fun i _ m =>
    match polynomials[i]! with
    | [(product, 1)] => if p.nodes[i].op == .mul then m.insertIfNew product i else m
    | _ => m
  Nat.fold p.nodes.size (init := { size := p.nodes.size, index, products }) fun i _ e =>
    match p.nodes[i] with
    | ⟨.eq, [a, b]⟩ =>
      if sorts.getD a none == some .int then
        ((e.add ⟨.le, [a, b]⟩).2.add ⟨.le, [b, a]⟩).2
      else if sorts.getD a none matches some (.word _) then
        ((e.add ⟨.wordLt, [a, b]⟩).2.add ⟨.wordLt, [b, a]⟩).2
      else e
    | ⟨.mod k, [a]⟩ => (e.addMod k a).2
    | ⟨.mul, _⟩ =>
      if linears[i]! == .term i && polynomials[i]! != .term i then e.addPolynomial i polynomials[i]!
      else e
    | ⟨op, _⟩ =>
      match sorts.getD i none, sums[i]! with
      | some (.word w), x =>
        if isSum op && used[i]! && x != .term i && x != linears[i]! then
          let (s, e) := e.addLinear sorts x
          let (m, e) := e.addMod (2 ^ w : Nat) s
          let (n, e) := e.add ⟨.wordToInt, [i]⟩
          (e.add ⟨.eq, [n, m]⟩).2
        else e
      | _, _ => e

def extend (p : Problem) (nodes : Array Node) : Problem := { p with nodes := p.nodes ++ nodes }

/-- The index of a node, if it is there. It does not matter whether `index` is right. -/
def find (p : Problem) (index : Index) (n : Node) : Option Nat :=
  index[n]?.filter fun i => p.nodes[i]? == some n

/-- The covers that hold because of what one node means. -/
def axiomsOf (p : Problem) (sorts : Array (Option Srt)) (linears sums : Array Linear)
    (polynomials : Array Polynomial) (index : Index) (i : Nat) (n : Node) : List Cover :=
  let find := find p index
  match n with
  | ⟨.eq, [a, b]⟩ =>
    (match find ⟨.le, [a, b]⟩, find ⟨.le, [b, a]⟩ with
    | some j, some k =>
      [[(i, .bool true), (j, .bool false), (k, .bool false)],
        [(j, .bool true), (i, .bool false)], [(k, .bool true), (i, .bool false)]]
    | _, _ => []) ++
    (match find ⟨.wordLt, [a, b]⟩, find ⟨.wordLt, [b, a]⟩ with
    | some j, some k =>
      [[(i, .bool true), (j, .bool true), (k, .bool true)],
        [(j, .bool false), (i, .bool false)], [(k, .bool false), (i, .bool false)]]
    | _, _ => []) ++
    (match p.nodes[a]?, p.nodes[b]? with
    | some ⟨.wordToInt, [x]⟩, some ⟨.mod m, [s]⟩ =>
      match sorts.getD x none with
      | some (.word w) =>
        if m = (2 ^ w : Nat) ∧ linears.getD s (.term s) = sums.getD x (.term x) then
          [[(i, .bool true)]]
        else []
      | _ => []
    | _, _ => []) ++
    (if sorts.getD a none = some .int ∧ sorts.getD b none = some .int ∧
        polynomials.getD a (.term a) = polynomials.getD b (.term b) then [[(i, .bool true)]]
      else [])
  | ⟨.mod k, [a]⟩ =>
    let sum := do
      let t ← find ⟨.mul, [← find ⟨.int (-k), []⟩, ← find ⟨.div k, [a]⟩]⟩
      find ⟨.eq, [i, ← find ⟨.add, [a, t]⟩]⟩
    match sum with
    | some e => [[(e, .bool true)]]
    | none => []
  | _ => []

def axioms (p : Problem) (index : Index) : Array Cover :=
  let sorts := p.sorts
  let linears := p.linears
  let sums := p.sums linears
  let polynomials := p.polynomials
  Nat.fold p.nodes.size (init := #[]) fun i _ covers =>
    covers ++ (axiomsOf p sorts linears sums polynomials index i p.nodes[i]).toArray

end Eremos.Cover
