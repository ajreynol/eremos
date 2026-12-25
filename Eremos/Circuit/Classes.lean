import Eremos.Circuit.Clauses
import Eremos.Circuit.Plan

/-!
# Terms of declared sorts that a guess makes equal

A guess says which equations are true. What follows from these by congruence is closed here, and
each step keeps its reason. So if a term is equal to another one that it should not be equal to, there
are facts that say why. None of this is trusted, because facts are checked.
-/

namespace Eremos.Circuit

/-- Why two terms are in the same class. -/
inductive Reason where
  | equation (e : Nat)
  /-- Both apply the same function to equal arguments. -/
  | call
  /-- The node `i` chooses between two terms. -/
  | choice (i : Nat) (isFirst : Bool)
deriving Inhabited

structure Edge where
  other : Nat
  /-- When the two became equal. A reason only needs what is older. -/
  time : Nat
  reason : Reason
deriving Inhabited

structure Classes where
  /-- For each node, another one in its class, or itself. -/
  parent : Array Nat
  edges : Std.HashMap Nat (Array Edge) := {}
  time : Nat := 0
deriving Inhabited

namespace Classes

partial def find (c : Classes) (i : Nat) : Nat :=
  let j := c.parent.getD i i
  if j == i then i else c.find j

/-- Join the classes of two terms, if they are not the same. -/
def join (c : Classes) (x y : Nat) (reason : Reason) : Classes :=
  let (u, v) := (c.find x, c.find y)
  if u == v then c
  else
    let { parent, edges, time } := c
    -- Classes are small, and the path to the one with the smaller index stays short.
    let parent := parent.set! (max u v) (min u v)
    let push (edges : Std.HashMap Nat (Array Edge)) (x y : Nat) :=
      edges.alter x fun all => some ((all.getD #[]).push { other := y, time, reason })
    { parent, edges := push (push edges x y) y x, time := time + 1 }

/-- Find the root of each class at once. -/
def compress (c : Classes) : Classes := Id.run do
  let { parent, edges, time } := c
  let mut parent := parent
  -- The root has the smallest index.
  for i in [0:parent.size] do parent := parent.set! i parent[parent[i]!]!
  return { parent, edges, time }

/-- The steps from one term to another one of its class, using only what is older than `before`. The
edges are a forest, so there is only one way. -/
partial def path (c : Classes) (x y before : Nat) : Option (List (Nat × Edge)) :=
  go x none
where
  go (u : Nat) (last : Option Nat) : Option (List (Nat × Edge)) :=
    if u == y then some []
    else ((c.edges[u]?).getD #[]).findSome? fun e =>
      if some e.other == last || e.time >= before then none
      else (go e.other (some u)).map ((u, e) :: ·)

end Classes

/-! ## Explanations -/

structure Explainer where
  classes : Classes
  planner : Planner
  /-- The facts that the search has. -/
  old : Std.HashSet Fact
  new : Array Fact := #[]
  /-- For two terms, the equation between them, once there are facts that say why it holds. -/
  done : Std.HashMap (Nat × Nat) Nat := {}

namespace Explainer

def add (s : Explainer) (f : Fact) : Explainer :=
  if s.old.contains f then s else { s with old := s.old.insert f, new := s.new.push f }

def equation (s : Explainer) (x y : Nat) : Nat × Explainer :=
  let (e, planner) := s.planner.equation x y
  (e, { s with planner := { planner with waiting := planner.waiting.push e } })

/-- Remember the neighbors of the terms on a path. -/
def pass (s : Explainer) (path : List Nat) : Explainer :=
  let { classes, planner, old, new, done } := s
  let add (all : Std.HashMap Nat (List Nat)) (u v : Nat) :=
    all.alter u fun l =>
      let l := l.getD []
      some (if l.length ≥ 3 || l.contains v then l else v :: l)
  let neighbors := (path.zip (path.drop 1)).foldl (init := planner.neighbors) fun all (u, v) =>
    add (add all u v) v u
  { classes, planner := { planner with neighbors }, old, new, done }

/-- Whether different paths meet at a term. -/
def isMeeting (s : Explainer) (u : Nat) : Bool := (s.planner.neighbors.getD u []).length ≥ 3

mutual

/-- The equations between the arguments of two calls, with facts that say why they hold. -/
partial def arguments (s : Explainer) (m n before : Nat) : List (Option Nat) × Explainer := Id.run do
  let nodes := s.planner.context.problem.nodes
  let mut s := s
  let mut equations := []
  for (x, y) in nodes[m]!.args.zip nodes[n]!.args do
    if s.planner.context.areEqual x y then equations := none :: equations
    else
      let (e, s') := if s.planner.context.isElement x then s.explain x y before else s.equation x y
      s := s'
      equations := some e :: equations
  return (equations.reverse, s)

/-- The equations on the path between two terms. Where different paths meet, there is an equation for
the part up to there, because it is needed again when the rest changes. -/
partial def steps (s : Explainer) (x y before : Nat) : List Nat × Explainer := Id.run do
  let some path := s.classes.path x y before | return ([], s)
  let mut s := s.pass (path.map (·.1) ++ [y])
  let mut all := []
  let ends := (path.drop 1).filterMap fun (u, _) => if s.isMeeting u then some u else none
  if path.length > 2 && !ends.isEmpty && ends.length + 1 < path.length then
    let mut u := x
    for v in ends ++ [y] do
      let (e, s') := s.explain u v before
      s := s'
      all := e :: all
      u := v
    return (all.reverse, s)
  for (u, edge) in path do
    match edge.reason with
    | .equation e => all := e :: all
    | .call =>
      let (equations, s') := s.arguments u edge.other edge.time
      let (e, s') := s'.equation u edge.other
      s := s'.add (.congruence u edge.other equations (.equal e))
      all := e :: all
    | .choice i isFirst =>
      let (e, s') := s.equation u edge.other
      s := s'.add (.choice i e isFirst)
      all := e :: all
  return (all.reverse, s)

/-- An equation between two terms of the same class, with facts that say why it holds. -/
partial def explain (s : Explainer) (x y before : Nat) : Nat × Explainer :=
  match s.done[(x, y)]? with
  | some e => (e, s)
  | none =>
    let (path, s) := s.steps x y before
    let (e, s) := match path with
      | [e] => (e, s)
      | _ =>
        let (e, s) := s.equation x y
        (e, s.add (.chain x path e))
    (e, { s with done := s.done.insert (x, y) e })

end

end Explainer

end Eremos.Circuit
