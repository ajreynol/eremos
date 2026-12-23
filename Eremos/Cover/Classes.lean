import Eremos.Cover.Graph
import Eremos.Equality

/-!
# Finding equal terms

Congruence closure that can be undone. It keeps classes of equal terms, a table with the
applications by the classes of their arguments, and a forest whose edges say why terms
were merged. A path in the forest gives the links that `Eremos/Equality.lean` checks. When a
class has an application of a constructor, the selectors of its terms equal the arguments,
and so do the arguments of any other one.

Only terms that matter for functions take part: applications, their arguments, terms of
declared sorts and datatypes, and what these are compared with.
-/

namespace Eremos.Cover

/-- What does not change during a search. -/
structure Equations where
  /-- Whether there is anything to do. -/
  enabled : Bool := false
  /-- Whether a term takes part. -/
  member : Array Bool := #[]
  /-- The applications that a term is an argument of. -/
  users : Array (Array Nat) := #[]
  /-- The equations that a term is a side of. -/
  equations : Array (Array Nat) := #[]
  /-- The nodes `ite` that have a term as their condition. -/
  branches : Array (Array Nat) := #[]
  /-- The members that are numbers. -/
  numbers : Array Nat := #[]

def Equations.ofGraph (g : Graph) : Equations := Id.run do
  let size := g.nodes.size
  let sorts := g.sorts
  let mut member := Array.replicate size false
  for i in [0:size] do
    if sorts[i]! matches some (.declared _) | some (.datatype _) then member := member.set! i true
    -- This includes the terms without variables in patterns.
    let n := g.nodes[i]!
    if n.op.isFunction then member := (i :: n.args).foldl (·.set! · true) member
  if !member.any id then return {}
  -- What a member is compared with is one too, and so are the branches of an `ite`.
  let mut changed := true
  while changed do
    changed := false
    for i in (List.range size).reverse do
      let link := match g.nodes[i]! with
        | ⟨.eq, [a, b]⟩ => if member[a]! != member[b]! then [a, b] else []
        | ⟨.ite, [_, a, b]⟩ =>
          if (member[i]! || member[a]! || member[b]!) && !(member[i]! && member[a]! && member[b]!)
          then [i, a, b] else []
        | _ => []
      unless link.isEmpty do
        member := link.foldl (·.set! · true) member
        changed := true
  for i in [0:size] do if g.isOpen i then member := member.set! i false
  let mut users := Array.replicate size #[]
  let mut equations := users
  let mut branches := users
  for i in [0:size] do
    if g.isOpen i then continue
    let n := g.nodes[i]!
    if n.op.isFunction then
      users := n.args.eraseDups.foldl (fun us a => us.modify a (·.push i)) users
    match n with
    | ⟨.eq, [a, b]⟩ =>
      if member[a]! then equations := (equations.modify a (·.push i)).modify b (·.push i)
    | ⟨.ite, [c, _, _]⟩ => if member[i]! then branches := branches.modify c (·.push i)
    | _ => pure ()
  let numbers := (Array.range size).filter fun i =>
    member[i]! && sorts[i]! matches some .int | some (.word _)
  return { enabled := true, member, users, equations, branches, numbers }

/-- How to undo a change. -/
inductive Undo where
  /-- The class of `small` was merged into another one, by an edge between `a` and `b`.
  Later merges can have reversed it. -/
  | merge (small a b : Nat)
  | application (key : Nat × List Nat)
  | value (key : Srt × Int)
  | known (root : Nat)
  | built (root : Nat)
deriving Inhabited

structure Classes where
  /-- A term of the class of each term, the same one for the whole class. -/
  root : Array Nat := #[]
  /-- The terms of a class, by its root. -/
  terms : Array (Array Nat) := #[]
  /-- The edge from each term of the forest. -/
  edge : Array (Option (Nat × Link)) := #[]
  /-- An application of each function to each list of classes. The key has the first
  application of the function. -/
  applications : Std.HashMap (Nat × List Nat) Nat := {}
  /-- An argument of a function with each value. -/
  values : Std.HashMap (Srt × Int) Nat := {}
  /-- A term with a single value or constructor in each class, by its root. -/
  known : Array (Option Nat) := #[]
  /-- An application of a constructor in each class, by its root. -/
  built : Array (Option Nat) := #[]
  /-- What to undo, with the length of the search's trail when it was done. -/
  trail : Array (Nat × Undo) := #[]
  /-- The part of the search's trail that has been looked at. -/
  seen : Nat := 0
  started : Bool := false
  /-- What follows from the classes, and the term that it restricts. -/
  found : Array (Goal × Nat) := #[]
  work : Nat := 0
deriving Inhabited

namespace Classes

def ofSize (n : Nat) : Classes where
  root := Array.range n
  terms := (Array.range n).map (#[·])
  edge := Array.replicate n none
  known := Array.replicate n none
  built := Array.replicate n none

/-- Make a term the root of its tree in the forest. -/
def reroot (c : Classes) (a : Nat) : Classes := Id.run do
  let mut c := c
  let mut t := a
  let mut above : Option (Nat × Link) := none
  for _ in [0:c.edge.size + 1] do
    let next := c.edge[t]!
    c := { c with edge := c.edge.set! t above }
    match next with
    | none => break
    | some (u, l) =>
      above := some (t, l)
      t := u
  return c

/-- Undo everything that was done after the search's trail had this length. -/
def backtrack (c : Classes) (size : Nat) : Classes := Id.run do
  let mut c := c
  while c.trail.back?.any (·.1 > size) do
    let (_, undo) := c.trail.back!
    c := { c with trail := c.trail.pop }
    match undo with
    | .merge small a b =>
      let big := c.root[small]!
      let moved := c.terms[small]!
      c := { c with
        root := moved.foldl (fun r t => r.set! t small) c.root
        terms := c.terms.modify big fun ts => ts.take (ts.size - moved.size)
        edge := c.edge.set! (if c.edge[a]!.any (·.1 == b) then a else b) none }
    | .application key => c := { c with applications := c.applications.erase key }
    | .value key => c := { c with values := c.values.erase key }
    | .known r => c := { c with known := c.known.set! r none }
    | .built r => c := { c with built := c.built.set! r none }
  return { c with seen := min c.seen size, found := #[] }

/-- The links that show that two terms of one class are equal, in the order in which the
checker can follow them. -/
partial def explain (g : Graph) (c : Classes) (goals : List (Nat × Nat)) : List Link :=
  let (_, links) := goals.foldl (fun s (a, b) => go a b s) ({}, #[])
  links.toList
where
  /-- The terms from `a` up to the root of its tree. -/
  path (a : Nat) (acc : Array Nat) : Array Nat :=
    match c.edge[a]! with
    | some (b, _) => path b (acc.push a)
    | none => acc.push a
  go (a b : Nat) (s : Std.HashSet Nat × Array Link) : Std.HashSet Nat × Array Link := Id.run do
    if a == b then return s
    let mut (up, down) := (path a #[], path b #[])
    -- Leave out what both paths have in common, except for the lowest such term.
    while up.size > 1 && down.size > 1 && up[up.size - 2]! == down[down.size - 2]! do
      up := up.pop
      down := down.pop
    let mut s := s
    for t in up.pop ++ down.pop do
      if s.1.contains t then continue
      s := (s.1.insert t, s.2)
      if let some (_, l) := c.edge[t]! then
        match l with
        | .congruence x y => for (x, y) in g.nodes[x]!.args.zip g.nodes[y]!.args do s := go x y s
        | .field i k => s := go (g.nodes[i]!.args.headD 0) k s
        | .argument x y _ => s := go x y s
        | _ => pure ()
        s := (s.1, s.2.push l)
    return s

/-- Look up an application, or add it. `at` is the length of the search's trail. -/
def enter (g : Graph) (i «at» : Nat) (c : Classes) : Nat × Classes :=
  let n := g.nodes[i]!
  let key := (g.head[i]!, n.args.map (c.root[·]!))
  let c := { c with work := c.work + 1 }
  match c.applications[key]? with
  | some j => (j, c)
  | none => (i, { c with
      applications := c.applications.insert key i, trail := c.trail.push («at», .application key) })

/-- What the selectors of terms that equal `k`, an application of a constructor, equal. -/
def fields (g : Graph) (q : Equations) (k : Nat) (terms : Array Nat) : List (Nat × Nat × Link) :=
  match g.nodes[k]! with
  | ⟨.construct d c, args⟩ =>
    terms.foldl (init := []) fun found t => q.users[t]!.foldl (init := found) fun found i =>
      match g.nodes[i]!.op with
      | .select e c' j => if c = c' ∧ d = e then (i, args[j]!, .field i k) :: found else found
      | _ => found
  | _ => []

/-- Merge the classes of terms, and those of other terms that are then equal. `at` is the
length of the search's trail. -/
partial def merge (g : Graph) (q : Equations) (doms : Array Dom) («at» : Nat) :
    List (Nat × Nat × Link) → Classes → Classes
  | [], c => c
  | (a, b, l) :: rest, c =>
    if c.root[a]! == c.root[b]! then merge g q doms «at» rest c
    else Id.run do
      -- Merge the smaller class, of `a`, into the other.
      let (a, b) := if c.terms[c.root[a]!]!.size ≤ c.terms[c.root[b]!]!.size then (a, b) else (b, a)
      let (small, big) := (c.root[a]!, c.root[b]!)
      let moved := c.terms[small]!
      let mut c := c.reroot a
      c := { c with
        edge := c.edge.set! a (some (b, l))
        root := moved.foldl (fun r t => r.set! t big) c.root
        terms := c.terms.modify big (· ++ moved)
        trail := c.trail.push («at», .merge small a b)
        work := c.work + moved.size }
      -- What the terms have in common.
      match c.known[small]!, c.known[big]! with
      | some x, some y =>
        if doms[x]!.single? != doms[y]!.single? then c := { c with found := c.found.push (.same x y, x) }
      | some x, none =>
        let others := c.terms[big]!.take (c.terms[big]!.size - moved.size)
        c := { c with
          known := c.known.set! big (some x), trail := c.trail.push («at», .known big)
          found := others.foldl (fun f t => f.push (.same t x, t)) c.found }
      | none, some y => c := { c with found := moved.foldl (fun f t => f.push (.same t y, t)) c.found }
      | none, none =>
        if doms[a]! != .any && doms[a]! != doms[b]! then
          c := { c with found := (c.found.push (.same a b, a)).push (.same a b, b) }
      let mut rest := rest
      match c.built[small]!, c.built[big]! with
      | some x, some y =>
        if g.head[x]! == g.head[y]! then
          for (j, x', y') in (List.range g.nodes[x]!.args.length).zip
              (g.nodes[x]!.args.zip g.nodes[y]!.args) do
            rest := (x', y', .argument x y j) :: rest
        else c := { c with found := c.found.push (.same x y, x) }
      | some x, none =>
        let others := c.terms[big]!.take (c.terms[big]!.size - moved.size)
        c := { c with built := c.built.set! big (some x), trail := c.trail.push («at», .built big) }
        rest := fields g q x others ++ rest
      | none, some y => rest := fields g q y moved ++ rest
      | none, none => pure ()
      for t in moved do
        for e in q.equations[t]! do
          if let ⟨.eq, [x, y]⟩ := g.nodes[e]! then
            if c.root[x]! == c.root[y]! && !(doms.getD e .any).itv.isTrue then
              c := { c with found := c.found.push (.equation e, e) }
        for i in q.users[t]! do
          let (other, c') := c.enter g i «at»
          c := c'
          if other != i && c.root[other]! != c.root[i]! then
            rest := (i, other, .congruence i other) :: rest
      return merge g q doms «at» rest c

/-- The largest class in which a change of one term's bounds is passed on to the others. -/
def maxShared : Nat := 16

/-- Take note of the domain of a term. -/
def visit (g : Graph) (q : Equations) (doms : Array Dom)
    («at» t : Nat) (c : Classes) : Classes := Id.run do
  let d := doms[t]!
  let mut c := { c with work := c.work + 1 }
  let mut new : List (Nat × Nat × Link) := []
  if d.itv.isTrue then
    if let ⟨.eq, [a, b]⟩ := g.nodes[t]! then
      if q.member[a]! then new := (a, b, .equation t) :: new
  if d.itv.isTrue || d.itv.isFalse then
    for i in q.branches[t]! do
      if let ⟨.ite, [_, a, b]⟩ := g.nodes[i]! then
        new := (i, if d.itv.isTrue then a else b, .branch i) :: new
  if q.member[t]! then
    let r := c.root[t]!
    match d.single?, g.sorts[t]! with
    | some n, some s =>
      match c.known[r]! with
      | some x => if doms[x]!.single? != some n then c := { c with found := c.found.push (.same t x, t) }
      | none =>
        c := { c with
          known := c.known.set! r (some t), trail := c.trail.push («at», .known r)
          found := c.terms[r]!.foldl (fun f u => if u == t then f else f.push (.same u t, u)) c.found }
      if d.point?.isSome && !q.users[t]!.isEmpty then
        match c.values[(s, n)]? with
        | some u => new := (t, u, .value t u) :: new
        | none => c := { c with
            values := c.values.insert (s, n) t, trail := c.trail.push («at», .value (s, n)) }
    | _, _ =>
      if d != .any && c.terms[r]!.size ≤ maxShared then
        for u in c.terms[r]! do
          if u != t && doms[u]!.meet d != doms[u]! then
            c := { c with found := c.found.push (.same u t, u) }
  return c.merge g q doms «at» new

/-- Look at everything that has changed. `changed` has the terms on the search's trail
that are new. -/
def update (g : Graph) (q : Equations) (doms : Array Dom)
    (size : Nat) (changed : Array Nat) (c : Classes) : Classes := Id.run do
  let mut c := c
  if !c.started then
    c := { c with started := true }
    for i in [0:g.nodes.size] do
      if g.nodes[i]!.op matches .construct .. && !g.isOpen i then
        c := { c with built := c.built.set! i (some i) }
    for i in [0:g.nodes.size] do
      if let ⟨.eq, [a, b]⟩ := g.nodes[i]! then
        if a == b && q.member[a]! then c := { c with found := c.found.push (.equation i, i) }
      if g.nodes[i]!.op.isFunction && !g.isOpen i then
        let (other, c') := c.enter g i 0
        c := c'
        if other != i then c := c.merge g q doms 0 [(i, other, .congruence i other)]
      if g.nodes[i]!.op matches .construct .. && !g.isOpen i then
        c := c.merge g q doms 0 (fields g q i #[i])
    for t in [0:g.nodes.size] do unless g.isOpen t do c := c.visit g q doms 0 t
  let first := size - changed.size
  for k in [0:changed.size] do c := c.visit g q doms (first + k + 1) changed[k]!
  return { c with seen := size }

end Classes

end Eremos.Cover
