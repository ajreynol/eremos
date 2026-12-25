import Eremos.Circuit.Clauses
import Eremos.Circuit.Plan

/-!
# Equations that hold in each branch of a disjunction

If each branch of an asserted disjunction makes two terms equal, over different terms in between, then
no equation of the problem says so. A search without one has to go through all combinations of branches
in a row of such disjunctions. So the equation is added here, with a fact for each branch. None of this
is trusted, because facts are checked.
-/

namespace Eremos.Circuit

/-- The largest number of branches, and of equations in a branch. -/
private def mostParts : Nat := 32

/-- The parts of a tree of binary nodes with the same operator. -/
partial def parts (nodes : Array Node) (op : Op) (i : Nat) (rest : List Nat) : List Nat :=
  match nodes[i]! with
  | ⟨o, [a, b]⟩ => if o == op then parts nodes op a (parts nodes op b rest) else i :: rest
  | _ => i :: rest

/-- The equations between terms, as steps from one to another one. -/
private abbrev Branch := Array (Nat × Nat × Nat)

/-- What can be reached from a term, with the equations on the way there in reverse. -/
private def reach (x : Nat) (b : Branch) : Array (Nat × List Nat) := Id.run do
  let mut all := #[(x, [])]
  let mut i := 0
  while h : i < all.size do
    let (u, path) := all[i]
    for (e, x, y) in b do
      for (v, w) in [(x, y), (y, x)] do
        if v == u && !all.any (·.1 == w) then all := all.push (w, e :: path)
    i := i + 1
  return all

/-- Equations that follow from each branch of a disjunction, with facts that say so. -/
def shortcuts (s : Planner) : Array Fact × Planner := Id.run do
  if s.links.size < 4 then return (#[], s)
  let nodes := s.context.problem.nodes
  let mut found : Array (Nat × Nat × List (List Nat)) := #[]
  for i in [0:nodes.size] do
    if s.context.known.values[i]! == some true && nodes[i]!.op matches .or then
      let branches := parts nodes .or i []
      if branches.length > mostParts then continue
      let branches := branches.map fun b => (parts nodes .and b []).toArray.filterMap fun e =>
        match nodes[e]! with
        | ⟨.eq, [x, y]⟩ => if s.context.isElement x then some (e, x, y) else none
        | _ => none
      if branches.any (fun b => b.isEmpty || b.size > mostParts) || branches.all (·.size == 1) then
        continue
      -- One equation is enough between terms that are equal to each other in all branches.
      let mut done : List Nat := []
      for x in branches.head!.toList.flatMap (fun (_, x, y) => [x, y]) |>.eraseDups do
        if done.contains x then continue
        let reached := branches.map (reach x)
        for (y, _) in reached.head! do
          if y == x then continue
          let paths := reached.filterMap fun r => (r.find? (·.1 == y)).map (·.2.reverse)
          if paths.length == reached.length then
            done := y :: done
            found := found.push (x, y, paths)
  let mut s := s
  let mut facts := #[]
  for (x, y, paths) in found do
    let (e, s') := s.equation x y
    s := { s' with waiting := s'.waiting.push e }
    for path in paths do
      if path != [e] then facts := facts.push (.chain x path e)
  return (facts, s.visitAll)

end Eremos.Circuit
