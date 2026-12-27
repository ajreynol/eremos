import Eremos.Problem

/-!
# Preparing a problem

Some scripts define the number that a bit-vector stands for as a sum over its bits,
`(ite (= ((_ extract 0 0) a) #b0) 0 1) + (ite (= ((_ extract 1 1) a) #b0) 0 2) + …`. As a sum, it says nothing
until most bits are known. Here such a node becomes `wordToInt a`, which has the same value.

What the assertions do not need then becomes `true`, so that no engine looks at it. The indices of the
nodes stay the same.
-/

namespace Eremos.Problem

/-- Whether node `i` is `2 ^ j` if bit `j` of `a` is one, and `0` otherwise. -/
def isBit (p : Problem) (a i j : Nat) : Bool :=
  match p.nodes[i]? with
  | some ⟨.ite, [c, x, y]⟩ =>
    p.nodes[x]? == some ⟨.int 0, []⟩ && p.nodes[y]? == some ⟨.int (2 ^ j : Nat), []⟩ &&
      match p.nodes[c]? with
      | some ⟨.eq, [e, z]⟩ => p.nodes[e]? == some ⟨.extract j j, [a]⟩ && p.nodes[z]? == some ⟨.word 1 0, []⟩
      | _ => false
  | _ => false

/-- Whether node `i` is the sum of the bits up to `j` of `a`, from the lowest one on. -/
def isSumOfBits (p : Problem) (a : Nat) : (i j : Nat) → Bool
  | i, 0 => p.isBit a i 0
  | i, j + 1 => match p.nodes[i]? with
    | some ⟨.add, [x, y]⟩ => p.isBit a y (j + 1) && isSumOfBits p a x j
    | _ => false

/-- The bit-vector whose bits a node sums up, if its last term is about the highest one. -/
def summedWord (p : Problem) (sorts : Array (Option Srt)) (n : Node) : Option Nat := do
  let ⟨.add, [x, y]⟩ := n | none
  let ⟨.ite, [c, _, _]⟩ ← p.nodes[y]? | none
  let ⟨.eq, [e, _]⟩ ← p.nodes[c]? | none
  let ⟨.extract (j + 1) _, [a]⟩ ← p.nodes[e]? | none
  if sorts.getD a none == some (.word (j + 2)) && p.isBit a y (j + 1) && p.isSumOfBits a x j then some a
    else none

/-- The same problem, with `wordToInt a` for each sum of all bits of `a`. -/
def recognize (p : Problem) : Problem :=
  let sorts := p.sorts
  { p with nodes := p.nodes.map fun n => match p.summedWord sorts n with
      | some a => ⟨.wordToInt, [a]⟩
      | none => n }

/-- Which nodes the assertions and patterns need. -/
def needed (p : Problem) : Array Bool :=
  let roots := p.asserts.toList ++ p.patterns.toList.flatMap fun (q, ts) => q :: ts
  let mark (used : Array Bool) (l : List Nat) : Array Bool := l.foldl (fun used i => used.setIfInBounds i true) used
  p.nodes.size.fold (init := mark (.replicate p.nodes.size false) roots) fun k _ used =>
    let i := p.nodes.size - 1 - k
    if used.getD i false then mark used (p.nodes.getD i default).args else used

/-- Whether the assertions are among some nodes, and all arguments of these too. -/
def isClosed (p : Problem) (used : Array Bool) : Bool :=
  p.asserts.all (used.getD · false) &&
    (List.range p.nodes.size).all fun i =>
      !used.getD i false || (p.nodes.getD i default).args.all (used.getD · false)

/-- The same problem, with `true` for each node that is not among some. -/
def restrict (p : Problem) (used : Array Bool) : Problem :=
  { p with nodes := p.nodes.mapIdx fun i n => if used.getD i false then n else ⟨.bool true, []⟩ }

end Eremos.Problem
