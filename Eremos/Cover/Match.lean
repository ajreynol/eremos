import Eremos.Cover.Classes
import Eremos.Rules

/-!
# Finding useful instances

A quantifier says something about every value, so the search has to choose the terms to put
for its variables. It looks for terms that match the quantifier's patterns, where a term
can be replaced by any other that is equal in the current cell.

It then works out what each instance says in the cell. One that is true there is of no use.
One that is false there refutes the cell, so it is better than all others.
-/

namespace Eremos.Cover

/-- What the search knows in a cell. -/
structure View where
  graph : Graph
  doms : Array Dom
  classes : Classes
  /-- The terms that matter in the cell and are not constants, by the first node with their
  operator. -/
  byHead : Array (Array Nat) := #[]
  /-- One relevant term of each class, by sorts, those of early instances first. Few
  quantifiers need this. -/
  ofSort : Thunk (Std.HashMap Srt (Array Nat)) := .pure {}

namespace View

def root (v : View) (t : Nat) : Nat := v.classes.root.getD t t

/-- `marked` are the relevant terms, and `byHead` those that are not constants for each operator,
by its first node. -/
def ofCell (graph : Graph) (doms : Array Dom) (classes : Classes) (marked : Array Nat)
    (byHead : Array (Array Nat)) : View :=
  let ofSort := Thunk.mk fun _ => Id.run do
    let mut ofSort := {}
    let mut seen : Std.HashSet Nat := {}
    let early := marked.toList.mergeSort fun a b =>
      graph.generation[a]! < graph.generation[b]! ||
        graph.generation[a]! == graph.generation[b]! && a ≤ b
    for t in early do
      let root := classes.root.getD t t
      if seen.contains root then continue
      let some s := graph.sorts[t]! | continue
      if s == .bool then continue
      seen := seen.insert root
      ofSort := ofSort.alter s fun ts => some ((ts.getD #[]).push t)
    return ofSort
  { graph, doms, classes, byHead, ofSort }

/-- Whether two terms have to be equal. -/
def same (v : View) (a b : Nat) : Bool :=
  v.root a == v.root b ||
    (v.doms[a]!.point?.isSome && v.doms[a]!.point? == v.doms[b]!.point? &&
      v.graph.sorts[a]! == v.graph.sorts[b]!)

/-- The terms that are equal to one. -/
def equals (v : View) (t : Nat) : Array Nat := v.classes.terms.getD (v.root t) #[t]

/-- Whether an equation between two terms is false in the cell, or between terms that are equal
to them. This goes through the equations about the term that has fewer. -/
def apart (v : View) (a b : Nat) : Bool :=
  let equations (t : Nat) : Array Nat := v.graph.uses.equations[t]!
  let size (t : Nat) : Nat := (v.equals t).foldl (fun n u => n + (equations u).size) 0
  let (a, b) := if size a ≤ size b then (a, b) else (b, a)
  let other := v.root b
  (v.equals a).any fun u => (equations u).any fun e =>
    v.doms[e]!.itv.isFalse && v.graph.nodes[e]!.args.any (v.root · == other)

/-- Whether two terms cannot be equal. -/
def different (v : View) (a b : Nat) : Bool :=
  v.doms[a]!.disjoint v.doms[b]! || (v.classes.apart v.doms (v.root a) (v.root b)).isSome ||
    v.apart a b

end View

/-! ## Matching -/

/-- The term for each variable plus one, or `0`. -/
abbrev Found := Array Nat

/-- The most matches to follow for one pattern. -/
def maxMatches : Nat := 5000

/-- The applications of an operator that matter in the cell. Of those in one class whose arguments
are in the same classes, there is only one. -/
structure Applications where
  terms : Array Nat := #[]
  /-- By the classes of their arguments. -/
  byArgs : Std.HashMap (List Nat) Nat := {}
  /-- By their own class. -/
  inClass : Std.HashMap Nat (Array Nat) := {}
deriving Inhabited

/-- What is kept while patterns are matched in one cell. -/
structure Matching where
  steps : Nat := 0
  /-- By the first node with the operator. -/
  applications : Std.HashMap Nat Applications := {}
  /-- For an operator and one of its arguments, the places in `Applications.terms` of the terms
  whose argument is in each class, by its root. -/
  places : Std.HashMap (Nat × Nat) (Std.HashMap Nat (Array Nat)) := {}
  /-- The terms for the levels of the variables of a pattern with which it is in a class. -/
  known : Std.HashMap (Nat × Nat) (List (List (Nat × Nat))) := {}

abbrev MatchM := StateM Matching

def applicationsOf (v : View) (head : Nat) : MatchM Applications := do
  if let some a := (← get).applications[head]? then return a
  let mut a : Applications := {}
  let mut seen : Std.HashSet (List Nat) := {}
  for u in v.byHead[head]! do
    let r := v.root u
    let args := v.graph.nodes[u]!.args.map v.root
    unless seen.contains (r :: args) do
      seen := seen.insert (r :: args)
      a := { a with
        terms := a.terms.push u, byArgs := a.byArgs.insertIfNew args u
        inClass := a.inClass.alter r fun us => some ((us.getD #[]).push u) }
  modify fun s => { s with applications := s.applications.insert head a }
  return a

/-- The places of the terms with an operator whose argument `k` is in a class. -/
def placesOf (v : View) (head k root : Nat) : MatchM (Array Nat) := do
  if let some m := (← get).places[(head, k)]? then return m.getD root #[]
  let mut m : Std.HashMap Nat (Array Nat) := {}
  for (u, i) in (← applicationsOf v head).terms.zipIdx do
    let r := v.root (v.graph.nodes[u]!.args.getD k 0)
    m := m.alter r fun places => some ((places.getD #[]).push i)
  let places := m.getD root #[]
  modify fun s => { s with places := s.places.insert (head, k) m }
  return places

/-- The class whose terms equal a term, among arguments of functions. Of these, all with the
same value are in one class, but the term itself does not have to be in it. -/
def classOf (v : View) (t : Nat) : Option Nat :=
  match v.doms[t]!.point?, v.graph.sorts[t]! with
  | some n, some s => v.classes.values[(s, n)]?.map v.root
  | _, _ => some (v.root t)

/-- What is known of a pattern before it is matched. -/
inductive Ground where
  /-- It has variables that have no term yet, or no value follows from the terms for them. -/
  | open
  /-- No term that matters equals it. -/
  | absent
  /-- It equals this term. -/
  | term (t : Nat)
deriving Inhabited

/-- The term that a pattern equals, if there are terms for all of its variables. That is a lookup,
and does not depend on how many terms are in the classes. -/
partial def groundOf (v : View) (base : Nat) (found : Found) (pattern : Nat) : MatchM Ground := do
  let g := v.graph
  let n := g.nodes[pattern]!
  if let .var l _ := n.op then
    return match found.getD (l - base) 0 with
      | 0 => .open
      | t + 1 => .term t
  if !g.isOpen pattern then return .term pattern
  if !n.op.isFunction || g.free[pattern]!.any fun (l, _) => found.getD (l - base) 0 == 0 then
    return .open
  let mut roots := []
  for p in n.args do
    match ← groundOf v base found p with
    | .open => return .open
    | .absent => return .absent
    | .term t => match classOf v t with
      | some r => roots := r :: roots
      | none => return .absent
  modify fun s => { s with steps := s.steps + 1 }
  match (← applicationsOf v g.head[pattern]!).byArgs[roots.reverse]? with
  | some t => return .term t
  | none => return .absent

/-- Leave out matches that put equal terms for the variables. -/
def distinct (v : View) (base : Nat) (vars : List (Nat × Srt)) (all : List Found) : List Found :=
  match all with
  | [] | [_] => all
  | _ => Id.run do
    let mut seen : Std.HashSet (List Nat) := {}
    let mut some_ := []
    for f in all do
      let key := vars.map fun (l, _) => match f.getD (l - base) 0 with
        | 0 => 0
        | t + 1 => v.root t + 1
      unless seen.contains key do
        seen := seen.insert key
        some_ := f :: some_
    return some_.reverse

mutual

/-- All ways to make a pattern equal to a term. The first variable has level `base`. -/
partial def matchTerm (v : View) (base : Nat) (pattern t : Nat) (found : Found) :
    MatchM (List Found) := do
  modify fun s => { s with steps := s.steps + 1 }
  let g := v.graph
  match ← groundOf v base found pattern with
  | .absent => return []
  | .term u => return if v.same u t then [found] else []
  | .open =>
    if let .var l s := g.nodes[pattern]!.op then
      return if g.sorts[t]! == some s then [found.set! (l - base) (t + 1)] else []
    let r := v.root t
    let vars := g.free[pattern]!
    if vars.any fun (l, _) => found.getD (l - base) 0 != 0 then
      matchClass v base pattern r found
    else
      -- This does not depend on the other variables, so it is the same for every match.
      let known ← match (← get).known[(pattern, r)]? with
        | some known => pure known
        | none => do
          let all ← matchClass v base pattern r (Array.replicate found.size 0)
          let known := all.map fun f => vars.map fun (l, _) => (l, f.getD (l - base) 0)
          modify fun s => { s with known := s.known.insert (pattern, r) known }
          pure known
      return known.map fun ts => ts.foldl (fun f (l, t) => f.set! (l - base) t) found

/-- All ways to make a pattern with an operator equal to a term of a class. -/
partial def matchClass (v : View) (base : Nat) (pattern root : Nat) (found : Found) :
    MatchM (List Found) := do
  let g := v.graph
  let mut all := []
  for u in (← applicationsOf v g.head[pattern]!).inClass.getD root #[] do
    all := (← matchArgs v base g.nodes[pattern]!.args g.nodes[u]!.args found) ++ all
  return distinct v base g.free[pattern]! all

partial def matchArgs (v : View) (base : Nat) (ps ts : List Nat) (found : Found) :
    MatchM (List Found) := do
  let g := v.graph
  -- What does not need a search comes first, because it can rule out the others.
  let settled (p t : Nat) : Option Bool :=
    if !g.isOpen p then some (v.same p t)
    else if let .var l _ := g.nodes[p]!.op then
      match found.getD (l - base) 0 with
      | 0 => none
      | u + 1 => some (v.same u t)
    else none
  let mut rest := []
  for (p, t) in ps.zip ts do
    match settled p t with
    | some true => pure ()
    | some false => return []
    | none => rest := (p, t) :: rest
  let mut all := [found]
  for (p, t) in rest.reverse do
    match all with
    | [] => return []
    | [f] => all ← matchTerm v base p t f
    | fs =>
      all := []
      for f in fs do all := (← matchTerm v base p t f) ++ all
  return all

end

/-- The places in `Applications.terms` of all terms that a term of a pattern can match, in order, or
`none` if these are not known to be few. Any argument that has to be in one class rules out the
others, and so does one that has to have some operator. -/
def candidates (v : View) (base head : Nat) (args : List Nat) (found : Found) :
    MatchM (Option (Array Nat)) := do
  let g := v.graph
  if !g.nodes[head]!.op.isFunction then return none
  let mut best : Option (Array Nat) := none
  let better (best : Option (Array Nat)) (new : Array Nat) : Option (Array Nat) :=
    if best.all (new.size < ·.size) then some new else best
  for (p, k) in args.zipIdx do
    match ← groundOf v base found p with
    | .open => pure ()
    | .absent => return some #[]
    | .term t => match classOf v t with
      | some r => best := better best (← placesOf v head k r)
      | none => return some #[]
  if best.isSome then return best
  let count := (← applicationsOf v head).terms.size
  for (p, k) in args.zipIdx do
    let inner := g.head[p]!
    if g.nodes[p]!.op.isFunction && 2 * v.byHead[inner]!.size < count then
      let mut places := #[]
      for (r, _) in (← applicationsOf v inner).inClass do
        places := places ++ (← placesOf v head k r)
      best := better best places
  return best.map (·.qsort (· < ·))

/-- All ways to make each term of a pattern equal to a term of the cell. -/
def matchPattern (v : View) (base count : Nat) (pattern : List Nat) : MatchM (List Found) := do
  let mut found : List Found := [Array.replicate count 0]
  let mut vars := []
  for t in pattern do
    let args := v.graph.nodes[t]!.args
    let head := v.graph.head[t]!
    let terms := (← applicationsOf v head).terms
    vars := vars ++ v.graph.free[t]!
    let mut next := []
    let mut size := 0
    for f in found do
      if size > maxMatches then break
      let places ← candidates v base head args f
      for i in [0:(places.map (·.size)).getD terms.size] do
        if size > maxMatches then break
        let u := terms[(places.map (·[i]!)).getD i]!
        modify fun s => { s with steps := s.steps + 1 }
        let new ← matchArgs v base args v.graph.nodes[u]!.args f
        size := size + new.length
        next := new ++ next
    found := distinct v base vars next
  return found

/-- The most terms to try for a variable that is in no pattern. -/
def maxTried : Nat := 30

/-- Put terms for the variables that the pattern does not have: any for one that does not
occur in the quantifier, and otherwise all that there are. If there is none, the match has a
`0` left. -/
def complete (v : View) (vars : List (Nat × Srt)) (occurs : Nat × Srt → Bool) (found : Found) :
    MatchM (List Found) := do
  let mut all := [found]
  for (x, k) in vars.zipIdx do
    if found.getD k 0 != 0 then continue
    let terms := v.ofSort.get.getD x.2 #[]
    let terms := if occurs x then terms.take maxTried else terms.take 1
    let steps := all.length * terms.size
    modify fun s => { s with steps := s.steps + steps }
    all := all.flatMap fun f =>
      if terms.isEmpty then [f] else terms.toList.map fun t => f.set! k (t + 1)
    all := all.take maxMatches
  return all

/-! ## What an instance says -/

/-- What is known of a term of an instance: a term that equals it, and its domain. -/
structure Value where
  term : Option Nat := none
  dom : Dom := .any
deriving Inhabited

partial def evaluate (v : View) (base : Nat) (found : Found) (a : Nat) :
    StateM (Std.HashMap Nat Value) Value := do
  let g := v.graph
  if !g.isOpen a then return { term := some a, dom := v.doms[a]! }
  if let some x := (← get)[a]? then return x
  let n := g.nodes[a]!
  let go := evaluate v base found
  let x ← match n.op, n.args with
    | .var l _, _ => match found.getD (l - base) 0 with
      | 0 => pure {}
      | t + 1 => pure { term := some t, dom := v.doms[t]! }
    | .forall .., _ | .witness .., _ => pure {}
    | .and, [b, c] =>
      let x ← go b
      if x.dom.itv.isFalse then pure { dom := .bool false } else pure (apply n.op [x, ← go c])
    | .or, [b, c] =>
      let x ← go b
      if x.dom.itv.isTrue then pure { dom := .bool true } else pure (apply n.op [x, ← go c])
    | .ite, [c, b, d] =>
      let x ← go c
      if x.dom.itv.isTrue then go b
      else if x.dom.itv.isFalse then go d
      else pure (apply n.op [x, ← go b, ← go d])
    | op, args => pure (apply op (← args.mapM go))
  modify (·.insert a x)
  return x
where
  /-- The rules say what follows for a term from what is known of its arguments. -/
  apply (op : Op) (args : List Value) : Value := Id.run do
    let get (j : Nat) : Dom := if j == 0 then .any else (args[j - 1]?.map (·.dom)).getD .any
    let mut dom : Dom := .any
    for (j, d) in implied get 0 ⟨op, List.range' 1 args.length⟩ do
      if j == 0 then dom := dom.meet d
    let some terms := args.mapM (·.term) | return { dom }
    if op == .eq then
      if let [a, b] := terms then
        if v.same a b then return { dom := .bool true }
        if v.different a b then return { dom := .bool false }
    let known := match op with
      | .apply .. => do
        v.classes.applications[(← v.graph.heads[op]?, terms.map v.root)]?
      | _ => v.graph.index[(⟨op, terms⟩ : Node)]?
    match known with
    | some t => return { term := some t, dom := dom.meet v.doms[t]! }
    | none => return { dom }

structure Match where
  quantifier : Nat
  /-- The terms for the variables, or `none` where any will do. -/
  terms : List (Option Nat)
  generation : Nat
  /-- The instance is false in the cell. -/
  refutes : Bool
deriving Inhabited

/-- The instances of a quantifier that say something new in the cell. Without `patterns`,
these are for all terms of the right sorts. -/
def matches_ (v : View) (usePatterns : Bool) (q : Nat) : MatchM (Array Match) := do
  let g := v.graph
  -- If there is no pattern, then it is better to look for a counterexample first.
  let plans := if usePatterns then (g.plans.getD q []).filter (!·.pattern.isEmpty) else [g.plan q []]
  -- Most quantifiers have no term for some operator.
  let plans := plans.filter (·.heads.all fun h => !v.byHead[h]!.isEmpty)
  if plans.isEmpty then return #[]
  let .forall base _ := g.nodes[q]!.op | return #[]
  let mut all := #[]
  let mut seen : Option (Std.HashSet (List Nat)) := none
  for plan in plans do
    let occurs := g.free[plan.body]!.contains
    let mut found ← matchPattern v base plan.vars.length plan.pattern
    if found.isEmpty then continue
    unless plan.complete do
      let mut completed := []
      for f in found do completed := (← complete v plan.vars occurs f) ++ completed
      found := completed
    let mut old := seen.getD <| (g.instances.getD q #[]).foldl (init := {}) fun s i =>
      s.insert (i.terms.map fun t => v.root t + 1)
    seen := none
    for f in found do
      let terms := f.toList.map fun t => if t == 0 then none else some (t - 1)
      let key := terms.map fun t => (t.map fun t => v.root t + 1).getD 0
      if old.contains key then continue
      -- Where any term will do, there is no use in another one.
      if key.contains 0 && old.any fun terms => (key.zip terms).all fun (k, t) => k == 0 || k == t then
        continue
      old := old.insert key
      let (x, memo) := (evaluate v base f plan.body).run {}
      modify fun s => { s with steps := s.steps + 1 + memo.size }
      if x.dom.itv.isTrue then continue
      let generation := terms.foldl (fun n t => max n (t.elim 0 (g.generation[·]!))) 0
      -- Without a pattern, there is less reason to think that an instance is useful.
      let generation := if plan.complete then generation else generation + 1
      all := all.push { quantifier := q, terms, generation, refutes := x.dom.itv.isFalse }
    seen := some old
  return all

end Eremos.Cover
