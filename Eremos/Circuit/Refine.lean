import Eremos.Circuit.Classes
import Eremos.Circuit.Numbers

/-!
# What a model of the clauses says about arrays and functions

The clauses do not say that a function has one value for equal arguments, or that equal arrays have
equal elements. So a model of them is a guess. Either it gives tables for all functions and arrays, or
it violates facts, which the search then gets as clauses. Nothing here is proven, because facts are
checked and a model is evaluated.
-/

namespace Eremos.Circuit

open Std.Sat

/-- The value of each gate, given those of the inputs. -/
def evaluate (g : Gates) (input : Nat → Bool) : ByteArray := Id.run do
  let mut values := ByteArray.emptyWithCapacity g.decls.size
  for k in [0:g.decls.size] do
    let get (r : AIG.Fanin) : Bool := (values.get! r.gate == 1) != r.invert
    let value := match g.decls[k]? with
      | some (.atom _) => input k
      | some (.gate l r) => get l && get r
      | _ => false
    values := values.push (if value then 1 else 0)
  return values

/-- What the search has guessed. -/
structure Guess where
  planner : Planner
  /-- The wires of the nodes. -/
  done : Array (Option Bundle)
  /-- The values of the gates. -/
  gates : ByteArray
  /-- The elements of the arrays of which nothing else is known. -/
  rows : Std.HashMap Nat (List (Val × Val)) := {}
  /-- Which terms of declared sorts are equal. -/
  classes : Classes
  /-- What gives numbers a value. -/
  numbers : Numbers := {}

namespace Guess

/-- The value of a term that is not an array. Each class of a declared sort has a value of its own. -/
def value (g : Guess) (i : Nat) : Option Val :=
  let get (r : AIG.Fanin) : Bool := (g.gates.get! r.gate == 1) != r.invert
  match g.done[i]? with
  | some (some (.bool r)) => some (.bool (get r))
  | some (some (.word w bits)) =>
    some (.word w (.ofNat w (bits.toArray.foldr (init := 0) fun r n => 2 * n + (get r).toNat)))
  | some (some (.number w bits)) =>
    some (.int (BitVec.ofNat w (bits.toArray.foldr (init := 0) fun r n => 2 * n + (get r).toNat)).toInt)
  | _ => match g.planner.context.sort i with
    | some (.declared s) => some (.element s (g.classes.find i))
    | some .int | some .real => g.numbers.value i
    | _ => none

/-- The value of an array. `done` has those that are known. -/
partial def array (g : Guess) (a : Nat) (done : Std.HashMap Nat Val) :
    Option Val × Std.HashMap Nat Val :=
  match done[a]? with
  | some v => (some v, done)
  | none =>
    let (v, done) := match g.planner.replaced[a]!, g.planner.context.problem.nodes[a]! with
      | some (b, _), _ => g.array b done
      | none, ⟨.write, [b, i, e]⟩ =>
        let (v, done) := g.array b done
        ((do (← v).write (← g.value i) (← g.value e)), done)
      | none, ⟨.ite, [c, x, y]⟩ => g.array (if g.value c == some (Val.bool true) then x else y) done
      | none, _ =>
        let start := match g.planner.context.sort a with
          | some s => s.default
          | none => none
        ((g.rows.getD a []).foldl (init := start) fun v (i, e) => v.bind (·.write i e), done)
    (v, match v with | some v => done.insert a v | none => done)

/-- What makes two calls equal: the function or the array, and the values of the arguments. -/
private def key (g : Guess) (c : Nat) : Option (Op × Nat × List Val) :=
  match g.planner.context.problem.nodes[c]! with
  | ⟨.read, [a, i]⟩ => (g.value i).map fun v => (.read, a, [v])
  | ⟨f, args⟩ => (args.mapM g.value).map (f, 0, ·)

end Guess

/-- Close the equations that a guess makes true under congruence. -/
partial def Guess.close (g : Guess) : Guess := Id.run do
  let nodes := g.planner.context.problem.nodes
  let mut classes := g.classes
  -- The newest first, because these can stand for several others.
  for e in g.planner.links.reverse do
    if g.value e == some (.bool true) then
      if let ⟨_, [x, y]⟩ := nodes[e]! then classes := classes.join x y (.equation e)
  for i in g.planner.elements do
    if let ⟨.ite, [c, x, y]⟩ := nodes[i]! then
      if let some (.bool b) := g.value c then
        classes := classes.join i (if b then x else y) (.choice i b)
  let calls := g.planner.calls.filter g.planner.context.isElement
  let mut g := { g with classes := classes.compress }
  let mut time := g.classes.time + 1
  while g.classes.time != time do
    time := g.classes.time
    let mut table : Std.HashMap (Op × Nat × List Val) Nat := {}
    let mut next := g.classes
    for c in calls do
      let some key := g.key c | continue
      match table[key]? with
      | none => table := table.insert key c
      | some m => next := next.join m c .call
    g := { g with classes := next.compress }
  return g

/-- A fact that says that two calls are equal if their arguments are, and the terms that it needs.
`isArray` says that they have no wires, so that an equation has to say so. -/
private def congruence (s : Planner) (m n : Nat) (isArray : Bool) : Fact × Planner := Id.run do
  let nodes := s.context.problem.nodes
  let mut s := s
  let mut equations := []
  for (x, y) in nodes[m]!.args.zip nodes[n]!.args do
    if s.context.areEqual x y then equations := none :: equations
    else
      let (e, s') := s.equation x y
      s := { s' with waiting := s'.waiting.push e }
      equations := some e :: equations
  let mut result := .wires
  if isArray then
    let (e, s') := s.equation m n
    s := { s' with waiting := s'.waiting.push e }
    result := .equal e
  return (.congruence m n equations.reverse result, s)

/-- Whether two calls are of the same function, or read the same array. -/
private def isSibling (nodes : Array Node) (m n : Nat) : Bool :=
  let (x, y) := (nodes[m]!, nodes[n]!)
  x.op == y.op && (!(x.op matches .read) || x.args.head? == y.args.head?)

/-- The fact that two calls violate, and others about the one of them that violated more facts before:
twice as many each time. Otherwise a table that is read at an unknown index would take a round for
each of its rows. -/
private def congruences (s : Planner) (m c : Nat) (isArray : Bool) (old : Std.HashSet Fact) :
    Array Fact × Planner := Id.run do
  let (first, s') := congruence s m c isArray
  if old.contains first then return (#[], s)
  let mut s := s'
  let mut all := #[first]
  let hits (i : Nat) : Nat := s.hits.getD i 0
  let (hot, other) := if hits m > hits c then (m, c) else (c, m)
  let count := 2 ^ min (hits hot) 12 - 1
  s := { s with hits := (s.hits.insert hot (hits hot + 1)).insert other (hits other + 1) }
  if count == 0 then return (all, s)
  let nodes := s.context.problem.nodes
  let calls := s.calls
  let start := (calls.findIdx? (· == other)).getD 0
  for k in [1:calls.size] do
    if all.size > count then break
    let n := calls[(start + k) % calls.size]!
    if n != hot && n != other && isSibling nodes n hot then
      let (fact, s') := congruence s (min n hot) (max n hot) isArray
      s := s'
      if !old.contains fact then all := all.push fact
  return (all, s)

/-- What to do with a guess. -/
inductive Verdict where
  | model (m : Model)
  /-- These facts are violated. The planner has the terms that they are about. -/
  | facts (all : Array Fact) (s : Planner)

/-- The indices at which two arrays differ, up to a few. -/
private def differences (u v : Val) : List Val :=
  let one (u v : Val) : List Val := (u.entries.filter fun (i, e) => v.read i != some e).map (·.1)
  ((one u v).take 20 ++ (one v u).take 20).eraseDups

/-- Look for facts that a guess violates. `old` are those that the search knows. -/
def judge (s : Planner) (done : Array (Option Bundle)) (gates : ByteArray) (numbers : Numbers)
    (old : Std.HashSet Fact) : Verdict := Id.run do
  let hasElements := !s.elements.isEmpty
  let nodes := s.context.problem.nodes
  let g : Guess := { planner := s, done, gates, numbers
                     classes := { parent := if hasElements then Array.range nodes.size else #[] } }
  let g := if hasElements then g.close else g
  let mut s := s
  let mut all := #[]
  let mut old := old
  -- Calls with equal arguments.
  let mut table : Std.HashMap (Op × Nat × List Val) Nat := {}
  let mut rows : Std.HashMap Nat (List (Val × Val)) := {}
  for c in g.planner.calls do
    let some key := g.key c | continue
    let isArray := s.context.sort c matches some (.array ..)
    if s.context.isElement c then
      table := table.insertIfNew key c
      continue
    match table[key]? with
    | none =>
      table := table.insert key c
      if let (.read, a, [i]) := key then
        if let some e := g.value c then rows := rows.insert a ((i, e) :: rows.getD a [])
    | some m =>
      if m != c && (isArray || g.value m != g.value c) then
        let mut (new, s') := congruences s m c (isArray || s.context.isNumber c) old
        if nodes[c]!.args.any s.context.isElement then
          -- The equations between these arguments need not be true yet.
          let x : Explainer := { classes := g.classes, planner := s', old }
          let (_, x) := x.arguments m c g.classes.time
          new := new ++ x.new
          s' := x.planner
        s := s'
        all := all ++ new
        old := new.foldl (init := old) (·.insert ·)
  if !all.isEmpty then return .facts all s
  -- Terms of declared sorts that are equal and must not be.
  if hasElements then
    let mut x : Explainer := { classes := g.classes, planner := s, old }
    for e in g.planner.links do
      if g.value e == some (.bool false) then
        if let ⟨_, [u, v]⟩ := nodes[e]! then
          if g.classes.find u == g.classes.find v then
            let (path, x') := x.steps u v g.classes.time
            x := if path == [e] then x' else x'.add (.chain u path e)
    for d in g.planner.distincts do
      if g.value d == some (.bool true) then
        let mut seen : Std.HashMap Nat Nat := {}
        for u in nodes[d]!.args do
          let root := g.classes.find u
          match seen[root]? with
          | none => seen := seen.insert root u
          | some v =>
            if u == v then
              x := x.add (.repeated d)
              continue
            let (e, x') := x.explain v u g.classes.time
            -- The explanation can be an equation in the other order.
            x := x'.add (.apart d e)
    if !x.new.isEmpty then return .facts x.new x.planner
  -- Numbers that are equal and must not be, and terms that are not distinct if none of them are equal.
  for d in g.planner.distincts do
    let args := nodes[d]!.args
    let isDistinct := g.value d != some (.bool false)
    if isDistinct && !s.context.isNumber (args.headD 0) then continue
    let mut seen : Std.HashMap Val Nat := {}
    let mut isRepeated := false
    for u in args do
      let some v := g.value u | continue
      match seen[v]? with
      | none => seen := seen.insert v u
      | some w =>
        isRepeated := true
        if !isDistinct then break
        if u == w then
          all := all.push (.repeated d)
          continue
        let (e, s') := s.equation w u
        s := { s' with waiting := s'.waiting.push e }
        all := all.push (.apart d e)
    unless isDistinct || isRepeated do
      let mut equations := []
      for (u, v) in pairsOf args do
        let (e, s') := s.equation u v
        s := { s' with waiting := s'.waiting.push e }
        equations := (e, true) :: equations
      all := all.push (.law d ((d, true) :: equations.reverse))
  all := all.filter (!old.contains ·)
  if !all.isEmpty then return .facts all s
  -- Equations between arrays.
  let g := { g with rows }
  let mut arrays := {}
  let mut index : Std.HashMap Val Nat := {}
  for i in g.planner.indices do if let some v := g.value i then index := index.insertIfNew v i
  for e in g.planner.equations do
    let ⟨_, [x, y]⟩ := g.planner.context.problem.nodes[e]! | continue
    let (u, arrays') := g.array x arrays
    let (v, arrays') := g.array y arrays'
    arrays := arrays'
    let (some u, some v) := (u, v) | continue
    let isEqual := g.value e == some (.bool true)
    if isEqual && u != v then
      for i in differences u v do
        let some k := index[i]? | continue
        let (m, s') := s.read x k
        let (n, s') := s'.read y k
        let fact := .congruence m n [some e, none] .wires
        if !old.contains fact then
          s := { s' with waiting := (s'.waiting.push m).push n }
          all := all.push fact
    else if !isEqual && u == v then
      if let some (.array t _) := g.planner.context.sort x then
        let (d, s') := s.add ⟨.difference, [x, y]⟩ t
        let (m, s') := s'.read x d
        let (n, s') := s'.read y d
        let (q, s') := s'.equation m n
        let fact := .difference e q
        if !old.contains fact then
          s := { s' with waiting := s'.waiting.push q }
          all := all.push fact
  if !all.isEmpty then return .facts all s
  -- Everything fits together.
  let mut m : Model := {}
  let t := g.planner.context
  for i in [0:t.problem.nodes.size] do
    if let ⟨.const name sort, _⟩ := t.problem.nodes[i]! then
      if sort matches .array .. then
        let (v, arrays') := g.array i arrays
        arrays := arrays'
        if let some v := v then m := m.set name v
      else if let some v := g.value i then m := m.set name v
  let mut tables : Std.HashMap Symbol Table := {}
  for ((f, _, args), c) in table do
    if let .apply name params result := f then
      let value := if result matches .array .. then (g.array c arrays).1 else g.value c
      if let (some v, some d) := (value, result.default) then
        tables := tables.alter ⟨name, params, result⟩ fun t =>
          let { rows, default } := t.getD { default := d }
          some { rows := rows.insert args v, default }
  return .model { m with tables := tables.fold (init := m.tables) fun all f t => all.insert f t }

end Eremos.Circuit
