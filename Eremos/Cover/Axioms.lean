import Eremos.Cover.Check

/-!
# Terms and covers to start from

The engine may talk about terms that the problem does not have. `extend` adds them as
new nodes, which changes nothing about the old ones. `axioms` gives covers that hold in
every model, and that relate the new terms to the old ones:

* `a = b`, `a ≤ b` or `b ≤ a` is false. If `a = b`, then both hold. So a search that
  splits on comparisons also covers `a ≠ b`.
* `a mod k` is `a - k * (a div k)`.
-/

namespace Eremos.Cover

/-- The index of each node. -/
abbrev Index := Std.HashMap Node Nat

/-- Nodes to add, and where to find each. -/
structure Extension where
  size : Nat
  nodes : Array Node := #[]
  index : Index

def Extension.add (e : Extension) (n : Node) : Nat × Extension :=
  match e.index[n]? with
  | some i => (i, e)
  | none =>
    let i := e.size + e.nodes.size
    (i, { e with nodes := e.nodes.push n, index := e.index.insert n i })

/-- The terms that `axioms` needs for a problem. -/
def extension (p : Problem) : Extension :=
  let sorts := p.sorts
  let index := Nat.fold p.nodes.size (init := (∅ : Index)) fun i _ index =>
    index.insertIfNew p.nodes[i] i
  Nat.fold p.nodes.size (init := { size := p.nodes.size, index }) fun i _ e =>
    match p.nodes[i] with
    | ⟨.eq, [a, b]⟩ =>
      if sorts.getD a none == some .int then
        ((e.add ⟨.le, [a, b]⟩).2.add ⟨.le, [b, a]⟩).2
      else e
    | ⟨.mod k, [a]⟩ =>
      let (q, e) := e.add ⟨.div k, [a]⟩
      let (m, e) := e.add ⟨.int (-k), []⟩
      let (t, e) := e.add ⟨.mul, [m, q]⟩
      let (d, e) := e.add ⟨.add, [a, t]⟩
      (e.add ⟨.eq, [i, d]⟩).2
    | _ => e

def extend (p : Problem) (nodes : Array Node) : Problem := { p with nodes := p.nodes ++ nodes }

/-- The index of a node, if it is there. It does not matter whether `index` is right. -/
def find (p : Problem) (index : Index) (n : Node) : Option Nat :=
  index[n]?.filter fun i => p.nodes[i]? == some n

/-- The covers that hold because of what one node means. -/
def axiomsOf (p : Problem) (index : Index) (i : Nat) (n : Node) : List Cover :=
  let find := find p index
  match n with
  | ⟨.eq, [a, b]⟩ =>
    match find ⟨.le, [a, b]⟩, find ⟨.le, [b, a]⟩ with
    | some j, some k =>
      [[(i, .bool true), (j, .bool false), (k, .bool false)],
        [(j, .bool true), (i, .bool false)], [(k, .bool true), (i, .bool false)]]
    | _, _ => []
  | ⟨.mod k, [a]⟩ =>
    let sum := do
      let t ← find ⟨.mul, [← find ⟨.int (-k), []⟩, ← find ⟨.div k, [a]⟩]⟩
      find ⟨.eq, [i, ← find ⟨.add, [a, t]⟩]⟩
    match sum with
    | some e => [[(e, .bool true)]]
    | none => []
  | _ => []

def axioms (p : Problem) (index : Index) : Array Cover :=
  Nat.fold p.nodes.size (init := #[]) fun i _ covers =>
    covers ++ (axiomsOf p index i p.nodes[i]).toArray

end Eremos.Cover
