import Eremos.Cover.Graph

/-!
# Constants that are defined in a part of the problem

A program verifier gives every value that a variable of the program has a name, and defines it where it is
used: `x₁ = e → …`, or `x₁ = e ∧ …` once that is negated. In the cells where that part does not matter, `x₁`
can be anything. So an instance for a term with `x₁` says nothing there, but one for the same term with `e`
does, and in the other cells the two say the same. The instances have `e`.

Nothing here is proven. Each term is right for an instance.
-/

namespace Eremos.Cover

/-- What a node is for the assertions: whether it helps if it is true, and whether it has to be. -/
structure Role where
  positive : Bool
  required : Bool
deriving BEq, Hashable

/-- The equations between terms that are not Booleans, with their roles, as far as they can be seen without
looking into quantifiers. -/
partial def equationsIn (p : Problem) (isBool : Nat → Bool) : Array (Nat × Role) :=
  (p.asserts.foldl (init := ({}, #[])) (visit { positive := true, required := true })).2
where
  visit (r : Role) (state : Std.HashSet (Nat × Role) × Array (Nat × Role)) (i : Nat) :
      Std.HashSet (Nat × Role) × Array (Nat × Role) :=
    let (seen, found) := state
    if seen.contains (i, r) then state
    else
      let state := (seen.insert (i, r), found)
      let n := p.nodes.getD i ⟨.bool true, []⟩
      let either (args : List Nat) (state : Std.HashSet (Nat × Role) × Array (Nat × Role)) :=
        args.foldl (init := state) fun state a =>
          visit { positive := false, required := false } (visit { positive := true, required := false } state a) a
      match n.op with
      | .not => n.args.foldl (visit { r with positive := !r.positive }) state
      | .and => n.args.foldl (visit { r with required := r.required && r.positive }) state
      | .or => n.args.foldl (visit { r with required := r.required && !r.positive }) state
      | .ite => match n.args with
        | [c, a, b] => [a, b].foldl (visit { r with required := false }) (either [c] state)
        | _ => state
      | .eq => match n.args with
        | [a, _] => if isBool a then either n.args state else (state.1, state.2.push (i, r))
        | _ => state
      | _ => state

/-- The constants with a definition, each with what it is equal to: there is only one equation about it, which can
be true but does not have to be. No definition leads back to its constant. -/
def definitionsOf (p : Problem) (sorts : Array (Option Srt)) : Std.HashMap Nat Nat := Id.run do
  let isConst (t : Nat) : Bool := (p.nodes[t]?.any (·.op matches .const ..))
  let equations := equationsIn p fun t => sorts.getD t none == some .bool
  -- For each constant, its equation if there is only one and that is right.
  let mut only : Std.HashMap Nat (Option Nat) := {}
  for (i, r) in equations do
    let right := r.positive && !r.required
    for t in p.nodes[i]!.args do
      if isConst t then
        only := only.alter t fun
          | none => some (if right then some i else none)
          | some old => some (if right && old == some i then old else none)
  let mut defs : Std.HashMap Nat Nat := {}
  for (i, _) in equations do
    let [a, b] := p.nodes[i]!.args | continue
    if defs.get? a == some b || defs.get? b == some a then continue
    for (t, e) in [(a, b), (b, a)] do
      if only[t]? == some (some i) && !reaches p defs t e then
        defs := defs.insert t e
        break
  return defs
where
  /-- Whether the constant `t` is in the term `e`, once the definitions so far are put in. -/
  reaches (p : Problem) (defs : Std.HashMap Nat Nat) (t e : Nat) : Bool := Id.run do
    let mut seen : Std.HashSet Nat := {}
    let mut stack := [e]
    for _ in [0:2 * p.nodes.size + 1] do
      let u :: rest := stack | return false
      stack := rest
      if u == t then return true
      if seen.contains u then continue
      seen := seen.insert u
      let next := match defs[u]? with
        | some e => [e]
        | none => (p.nodes.getD u ⟨.bool true, []⟩).args
      stack := next.filter (!seen.contains ·) ++ stack
    return true

/-- A term with the definitions of the constants in it. -/
partial def expand (t : Nat) : GraphM Nat := do
  let g ← get
  if g.definitions.isEmpty then return t
  if let some u := g.expanded[t]? then return u
  let u ← match g.definitions[t]? with
    | some e => expand e
    | none =>
      let n := g.nodes[t]!
      -- A witness has a formula as its argument.
      if n.args.isEmpty || n.op matches .witness .. then pure t
      else
        let args ← n.args.mapM expand
        if args == n.args then pure t else Graph.add ⟨n.op, args⟩
  modify fun g => { g with expanded := g.expanded.insert t u }
  return u

/-- The terms for an instance of `q`, with the definitions of constants unless that is there already. -/
def expandTerms (q : Nat) (terms : List Nat) : GraphM (List Nat) := do
  let expanded ← terms.mapM expand
  if expanded == terms || ((← get).instances.getD q #[]).any (·.terms == expanded) then return terms
  return expanded

end Eremos.Cover
