import Eremos.Dom
import Eremos.Linear
import Eremos.Polynomial
import Eremos.Quantifier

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
* A value of a datatype is what a constructor builds from its fields, or another
  constructor builds it.
* A quantifier is false, or its instance is true.
-/

namespace Eremos

/-- What the checker computes about the nodes of a problem. -/
structure Tables where
  sorts : Array (Option Srt)
  linears : Array Linear
  sums : Array Linear
  polynomials : Array Polynomial
  free : Array (List (Nat × Srt))
deriving Inhabited

def Problem.tables (p : Problem) : Tables :=
  let linears := p.linears
  { sorts := p.sorts, linears, sums := p.sums linears, polynomials := p.polynomials, free := p.free }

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

/-- The number that a node is, if it is a literal other than `0`. -/
def literalAt (p : Problem) (i : Nat) : Option Int :=
  match p.nodes[i]? with
  | some ⟨.int k, []⟩ => if k = 0 then none else some k
  | _ => none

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
  | ⟨.wordLt, [a, b]⟩ =>
    if (difference a b).terms = [] then [[(i, .bool (0 < (difference a b).const))]] else []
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
  | _ => []
where
  /-- What the second number is more than the first. -/
  difference (a b : Nat) : Linear :=
    (t.linears.getD b (.term b)).sub (t.linears.getD a (.term a))
  /-- The node equals another one, if there is a node that says so. -/
  equation (other : Option Nat) : List Cover :=
    match other.bind fun j => find p index ⟨.eq, [i, j]⟩ with
    | some e => [[(e, .bool true)]]
    | none => []

/-- Why a cover holds. -/
inductive Axiom where
  /-- What the node with this index means. -/
  | node (i : Nat)
  | instance (i : Instance)
deriving Repr, Inhabited

def Axiom.covers (p : Problem) (t : Tables) (index : Index) : Axiom → List Cover
  | .node i => match p.nodes[i]? with
    | some n => axiomsOf p t index i n
    | none => []
  | .instance i => (i.covers p t.sorts t.free).map (·.map fun (j, b) => (j, .bool b))

end Cover

end Eremos
