import Eremos.Circuit.Clauses
import Eremos.Circuit.Plan

/-!
# Terms that are one of a few constants

Some assertions say that a term of a declared sort is one of a few constants, such as the entries of
the table of a finite group. Then an application to terms that are not constants is equal to one of a
few others. The facts about these are added at the start, because the search needs most of them. None
of this is trusted, because facts are checked.
-/

namespace Eremos.Circuit

/-- The largest number of constants for a term. -/
private def most : Nat := 16

/-- The largest number of facts about applications at the start. -/
private def mostFacts : Nat := 1000000

/-- With at most this many, there are also those that only help the search. -/
private def fewFacts : Nat := 300000

/-- The parts of a disjunction. -/
private partial def disjuncts (nodes : Array Node) (i : Nat) (rest : List Nat) : List Nat :=
  match nodes[i]! with
  | ⟨.or, [a, b]⟩ => disjuncts nodes a (disjuncts nodes b rest)
  | _ => i :: rest

/-- For some terms, constants of which each must be one. -/
abbrev Ranges := Std.HashMap Nat (Array Nat)

/-- All ways to choose one from each list, or `none` if there are too many. -/
private def choices (all : List (List Nat)) : Option (List (List Nat)) :=
  if all.foldl (init := 1) (fun n l => n * l.length) > 100 then none
  else some <| all.foldr (init := [[]]) fun l rest => l.flatMap fun x => rest.map (x :: ·)

/-- The applications that an application can be equal to, if its arguments are in these ranges. -/
private def instancesOf (s : Planner) (ranges : Ranges) (i : Nat) : Option (List Nat) := do
  let n := s.context.problem.nodes[i]!
  let lists ← n.args.mapM fun a =>
    if s.context.isElement a then (ranges[a]?).map (·.toList) else some [a]
  (← choices lists).mapM fun args => s.index[({ n with args } : Node)]?

/-- The terms that the assertions restrict to constants, and those of which that follows. -/
def ranges (s : Planner) : Ranges := Id.run do
  let nodes := s.context.problem.nodes
  let isConst (i : Nat) : Bool := nodes[i]!.op matches .const ..
  let mut all : Ranges := {}
  let mut constants : Array Nat := #[]
  for i in [0:nodes.size] do
    if s.context.known.values[i]! == some true && nodes[i]!.op matches .or then
      let parts := disjuncts nodes i []
      let sides := parts.filterMap fun e => match nodes[e]! with
        | ⟨.eq, [x, y]⟩ => if s.context.isElement x then some (x, y) else none
        | _ => none
      if sides.length == parts.length then
        let (a, b) := sides.head!
        for t in [a, b] do
          let others := sides.filterMap fun (x, y) =>
            if x == t then some y else if y == t then some x else none
          if others.length == parts.length && others.length <= most && others.all isConst then
            if (all[t]?).all (·.size > others.length) then
              all := all.insert t others.eraseDups.toArray
              constants := constants ++ others
  if all.isEmpty then return all
  for c in constants do if !all.contains c then all := all.insert c #[c]
  -- Arguments have smaller indices.
  for t in s.elements.qsort (· < ·) do
    if !all.contains t then
      let parts := match nodes[t]! with
        | ⟨.ite, [_, x, y]⟩ => some [x, y]
        | ⟨.apply .., _⟩ => instancesOf s all t
        | _ => none
      let range := do
        let ranges ← (← parts).mapM (all[·]?)
        let range := (ranges.foldl (init := #[]) (· ++ ·)).toList.eraseDups
        if range.length > most then none else some range.toArray
      if let some range := range then all := all.insert t range
  return all

/-- What the facts at the start are collected in. -/
private structure Collector where
  planner : Planner
  facts : Array Fact := #[]
  /-- For some terms, the equations with constants. -/
  values : Std.HashMap Nat (Array (Nat × Nat)) := {}

namespace Collector

private def equation (s : Collector) (x y : Nat) : Nat × Collector :=
  let { planner, facts, values } := s
  let (e, planner) := planner.equation x y
  -- A new node is not part of the plan yet.
  let planner := if planner.state.get! e != 0 then planner
    else { planner with waiting := planner.waiting.push e }
  (e, { planner, facts, values })

private def add (s : Collector) (f : Fact) : Collector := { s with facts := s.facts.push f }

/-- The equations between a term and these constants. -/
private def valuesOf (s : Collector) (t : Nat) (range : Array Nat) :
    Array (Nat × Nat) × Collector := Id.run do
  let old := s.values.getD t #[]
  if range.all fun c => old.any (·.1 == c) then return (old, s)
  let mut s := s
  let mut all := old
  for c in range do
    if !all.any (·.1 == c) then
      let (e, s') := s.equation t c
      s := s'
      all := all.push (c, e)
  return (all, { s with values := s.values.insert t all })

/-- If two of three terms are equal to the other one, then they are equal. -/
private def triangle (s : Collector) (e x y c : Nat) : Collector :=
  let (p, s) := s.equation x c
  let (q, s) := s.equation y c
  s.add (.chain x [p, q] e) |>.add (.chain x [e, q] p) |>.add (.chain y [e, p] q)

/-- A term is only equal to one of the constants. -/
private def onlyOne (s : Collector) (t : Nat) (range : Array Nat) : Collector := Id.run do
  let (values, s) := s.valuesOf t range
  let mut s := s
  for i in [0:values.size] do
    for j in [0:i] do
      let ((c, p), (d, q)) := (values[i]!, values[j]!)
      let (e, s') := s.equation c d
      s := s'.add (.chain c [p, q] e)
  return s

/-- Constants that are said to be distinct are not equal. -/
private def apart (s : Collector) (constants : Array Nat) : Collector := Id.run do
  let all := s.planner.distincts.map fun a =>
    (a, s.planner.context.problem.nodes[a]!.args.toArray.filter constants.contains)
  let mut s := s
  for (a, args) in all do
    for i in [0:args.size] do
      for j in [0:i] do
        let (e, s') := s.equation args[i]! args[j]!
        s := s'.add (.apart a e)
  return s

/-- What an application is, for all values of its arguments. -/
private def call (s : Collector) (ranges : Ranges) (isRich : Bool) (i : Nat)
    (instances : List (Nat × List (Nat × Nat))) : Collector := Id.run do
  let isElement := s.planner.context.isElement i
  let mut s := s
  for (j, args) in instances do
    if j != i then
      let mut equations := []
      for (x, y) in args do
        if x == y then equations := none :: equations
        else
          let (values, s') := s.valuesOf x (ranges.getD x #[])
          s := s'
          equations := (values.find? (·.1 == y)).map (·.2) :: equations
      equations := equations.reverse
      if !isElement then s := s.add (.congruence i j equations .wires)
      else if let (some u, some v) := (ranges[i]?, ranges[j]?) then
        let (qs, s') := s.valuesOf j v
        let (ps, s') := s'.valuesOf i (u ++ v)
        s := s'
        for (c, q) in qs do
          if let some (_, p) := ps.find? (·.1 == c) then
            s := s.add (.congruence i j equations (.implied p q))
            if isRich then s := s.add (.congruence j i equations (.implied q p))
  return s

end Collector

/-- Facts for the start of a search, and the plan with the terms that these need. -/
def instances (s : Planner) : Array Fact × Planner := Id.run do
  if s.elements.isEmpty then return (#[], s)
  let ranges := ranges s
  if ranges.isEmpty then return (#[], s)
  let nodes := s.context.problem.nodes
  let isRanged (i : Nat) : Bool := (ranges[i]?).any (· != #[i])
  -- What is needed of the nodes, because there will be more of them, and nothing else may use the
  -- array then.
  let calls := s.calls.filterMap fun i =>
    let args := nodes[i]!.args
    if args.any isRanged then
      (instancesOf s ranges i).map fun all => (i, all.map fun j => (j, args.zip nodes[j]!.args))
    else none
  let links := s.links.filterMap fun e => match nodes[e]! with
    | ⟨_, [x, y]⟩ => if isRanged x && isRanged y then some (e, x, y) else none
    | _ => none
  let elements := s.elements
  let count := calls.foldl (init := 0) fun n (i, all) => n + all.length * (ranges.getD i #[0]).size
  let mut c : Collector := { planner := s }
  c := c.apart (ranges.fold (init := #[]) fun all i r => if r == #[i] then all.push i else all)
  for t in elements do
    if isRanged t then c := c.onlyOne t (ranges.getD t #[])
  for (e, x, y) in links do
    for d in (ranges.getD x #[] ++ ranges.getD y #[]).toList.eraseDups do c := c.triangle e x y d
  if count <= mostFacts then
    for (i, all) in calls do c := c.call ranges (2 * count <= fewFacts) i all
  return (c.facts, c.planner.visitAll)

end Eremos.Circuit
