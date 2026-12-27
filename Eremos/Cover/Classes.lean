import Eremos.Cover.Core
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

/-- Terms and functions below this are part of a number that stands for an application. -/
def maxPacked : Nat := 2 ^ 20 - 1

/-- The arguments of a node, if there are one or two: the first plus one in the lowest 20 bits, the
second plus one or `0` in the next ones, then whether their order does not matter, and whether it is an
equation. For other nodes it is `0`. -/
def shapeOf (n : Node) : Nat :=
  let unordered := if n.op matches .mul | .eq then 2 ^ 40 else 0
  let equation := if n.op matches .eq then 2 ^ 41 else 0
  match n.args with
  | [a] => if a < maxPacked then a + 1 else 0
  | [a, b] =>
    if a < maxPacked && b < maxPacked then a + 1 + 2 ^ 20 * (b + 1) + unordered + equation else 0
  | _ => 0

namespace Shape

@[inline] def first (n : Nat) : Nat := (n &&& 0xfffff) - 1
@[inline] def hasSecond (n : Nat) : Bool := (n >>> 20) &&& 0xfffff != 0
@[inline] def second (n : Nat) : Nat := ((n >>> 20) &&& 0xfffff) - 1
@[inline] def isUnordered (n : Nat) : Bool := (n >>> 40) &&& 1 == 1
@[inline] def isEquation (n : Nat) : Bool := n >>> 41 == 1

end Shape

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
  /-- How many of `Graph.joined` have been looked at. -/
  joined : Nat := 0
  /-- For each node, see `shapeOf`. -/
  shapes : Array Nat := #[]
deriving Inhabited

/-- The equations for a graph that has grown. Also returns the ground members that are new. -/
def Equations.extend (q : Equations) (g : Graph) : Equations × Array Nat :=
  if !g.functional then ({}, #[])
  else
    let new := (g.joined.extract q.joined g.joined.size).filter (!g.isOpen ·)
    ({
      enabled := true, member := g.member
      users := g.uses.functions, equations := g.uses.equations, branches := g.uses.branches
      numbers := q.numbers ++ new.filter (g.sorts[·]! matches some .int | some .real | some (.word _))
      joined := g.joined.size
      shapes := (Array.range' q.shapes.size (g.nodes.size - q.shapes.size)).foldl
        (fun shapes i => shapes.push (shapeOf g.nodes[i]!)) q.shapes }, new)

/-- The sides of an equation. -/
@[inline] def Equations.sides (q : Equations) (g : Graph) (i : Nat) : Option (Nat × Nat) :=
  let shape := q.shapes[i]!
  if shape == 0 then match g.nodes[i]! with
    | ⟨.eq, [a, b]⟩ => some (a, b)
    | _ => none
  else if Shape.isEquation shape then some (Shape.first shape, Shape.second shape) else none

/-- An application of a function to one or two classes, as a number. -/
structure Key where
  code : Nat
deriving BEq, Inhabited

instance : Hashable Key :=
  ⟨fun k => let h := k.code.toUInt64 * 0x9E3779B97F4A7C15; h ^^^ (h >>> 32)⟩

/-- The key for a function with the first application `head`, and the roots `a` and `b` plus one, where
`b` is `0` if there is one argument. It is `none` if one of them is too large. -/
@[inline] def Key.of? (head a b : Nat) : Option Key :=
  if head ≤ maxPacked && a ≤ maxPacked && b ≤ maxPacked then
    -- Unlike shifting, multiplying small numbers is fast.
    some ⟨head + 1048576 * (a + 1048576 * b)⟩
  else none

/-- Whether a node is an equation between members. As a function of its sides, it has the same
value for equal ones: if `a = b` and `b ≠ c`, then `a ≠ c`. -/
@[inline] def Equations.compares (q : Equations) (g : Graph) (i : Nat) : Bool :=
  match q.sides g i with
  | some (a, _) => q.member[a]!
  | none => false

/-- How to undo a change. -/
inductive Undo where
  /-- The class of `small` was merged into another one, by an edge between `a` and `b`.
  Later merges can have reversed it. -/
  | merge (small a b : Nat)
  | application (key : Key)
  | wide (key : Nat × List Nat)
  | value (key : Srt × Dom.Single)
  | known (root : Nat)
  | built (root : Nat)
  | distinct (root : Nat)
deriving Inhabited

structure Classes where
  /-- A term of the class of each term, the same one for the whole class. -/
  root : Array Nat := #[]
  /-- The terms of a class, by its root. -/
  terms : Array (Array Nat) := #[]
  /-- The next term on the way to the root of the tree of the forest, or the term itself. -/
  parent : Array Nat := #[]
  /-- Why these are equal. -/
  link : Array Link := #[]
  /-- An application of each function to each one or two classes. -/
  applications : Std.HashMap Key Nat := {}
  /-- The same for other lists of classes, and for terms with a large number. The key has the first
  application of the function. -/
  wide : Std.HashMap (Nat × List Nat) Nat := {}
  /-- An argument of a function with each value. -/
  values : Std.HashMap (Srt × Dom.Single) Nat := {}
  /-- A term with a single value or constructor in each class, by its root. -/
  known : Array (Option Nat) := #[]
  /-- An application of a constructor in each class, by its root. -/
  built : Array (Option Nat) := #[]
  /-- The arguments of nodes `distinct` in each class, by its root: the nodes, and their
  indices. -/
  distinct : Array (List (Nat × Nat)) := #[]
  /-- What to undo. -/
  trail : Array Undo := #[]
  /-- The length of the search's trail when each of these was done. -/
  places : Array Nat := #[]
  /-- The part of the search's trail that has been looked at. -/
  seen : Nat := 0
  /-- How much of `trail` there was when no term contained itself. -/
  uncircled : Nat := 0
  /-- How much of `trail` is as it was when patterns were matched last. -/
  kept : Nat := 0
  /-- The roots of classes that were part of others then, but may not be now. -/
  undone : Array Nat := #[]
  /-- Other terms to look at, although nothing about them has changed: they are new. -/
  pending : Array Nat := #[]
  /-- What follows from the classes, and the term that it restricts. -/
  found : Array (Goal × Nat) := #[]
  work : Nat := 0
deriving Inhabited

namespace Classes

/-- The edge from a term of the forest. -/
def edge (c : Classes) (t : Nat) : Option (Nat × Link) :=
  let u := c.parent[t]!
  if u == t then none else some (u, c.link[t]!)

/-- An application of a function to classes that are given by their roots. -/
def application? (c : Classes) (head : Nat) (roots : List Nat) : Option Nat :=
  let key := match roots with
    | [a] => Key.of? head (a + 1) 0
    | [a, b] => Key.of? head (a + 1) (b + 1)
    | _ => none
  match key with
  | some key => c.applications[key]?
  | none => c.wide[(head, roots)]?

/-- Take note of how to undo a change. -/
@[inline] def log (c : Classes) («at» : Nat) (u : Undo) : Classes :=
  { c with trail := c.trail.push u, places := c.places.push «at» }

/-- Give each new node of a graph a class of its own. -/
def extend (c : Classes) (g : Graph) : Classes :=
  let start := c.root.size
  let new := g.nodes.size - start
  let ground := g.groundFrom start
  { c with
    root := c.root ++ Array.range' start new
    terms := ground.foldl (fun terms i => terms.set! i #[i]) (c.terms ++ Array.replicate new #[])
    parent := c.parent ++ Array.range' start new
    link := c.link ++ Array.replicate new default
    known := c.known ++ Array.replicate new none
    distinct := c.distinct ++ Array.replicate new []
    built := ground.foldl (init := c.built ++ Array.replicate new none) fun built i =>
      if g.nodes[i]!.op matches .construct .. then built.set! i (some i) else built }

/-- The terms to look at because of a node that is new: also the arguments of a function, whose
values matter from then on. -/
def toMeet (g : Graph) (i : Nat) : List Nat :=
  let n := g.nodes[i]!
  if n.op.isFunction || g.isProduct i then i :: n.args else [i]

/-- The terms to look at because a node has become a member: also the equations that it is a
side of, and the condition if it is an `ite`. -/
def toMeetMember (g : Graph) (i : Nat) : List Nat :=
  let conditions := match g.nodes[i]! with
    | ⟨.ite, [c, _, _]⟩ => [c]
    | _ => []
  i :: conditions ++ g.uses.equations[i]!.toList

/-- Make a term the root of its tree in the forest. -/
partial def reroot (c : Classes) (a : Nat) : Classes := go a a default c
where
  /-- Turn the edge from `t` to its parent, and give it one to `above`. -/
  go (t above : Nat) (link : Link) (c : Classes) : Classes :=
    let next := c.parent[t]!
    let old := c.link[t]!
    let c := { c with parent := c.parent.set! t above, link := c.link.set! t link }
    if next == t then c else go next t old c

/-- Undo everything that was done after the search's trail had this length. -/
partial def backtrack (c : Classes) (size : Nat) : Classes :=
  if c.places.back?.all (· ≤ size) then
    let left := c.trail.size
    { c with seen := min c.seen size, uncircled := min c.uncircled left, kept := min c.kept left, found := #[] }
  else
    let undo := c.trail.back!
    let c := { c with trail := c.trail.pop, places := c.places.pop }
    match undo with
    | .merge small a b =>
      let c := if c.trail.size < c.kept then { c with undone := c.undone.push small } else c
      let big := c.root[small]!
      let moved := c.terms[small]!
      let few := c.distinct[small]!.length
      let child := if c.parent[a]! == b then a else b
      let c := { c with
        root := moved.foldl (fun r t => r.set! t small) c.root
        terms := c.terms.modify big fun ts => ts.shrink (ts.size - moved.size)
        parent := c.parent.set! child child }
      (if few == 0 then c else { c with distinct := c.distinct.modify big (·.drop few) }).backtrack size
    | .application key => { c with applications := c.applications.erase key }.backtrack size
    | .wide key => { c with wide := c.wide.erase key }.backtrack size
    | .value key => { c with values := c.values.erase key }.backtrack size
    | .known r => { c with known := c.known.set! r none }.backtrack size
    | .built r => { c with built := c.built.set! r none }.backtrack size
    | .distinct r => { c with distinct := c.distinct.modify r (·.tail) }.backtrack size

/-- Links that have been found, and the terms whose edges they are for. -/
structure Trace where
  links : Array Link := #[]
  few : Array Nat := #[]
  /-- These are in a set when there are many. -/
  many : Std.HashSet Nat := {}
deriving Inhabited

/-- The links that show that two terms of one class are equal, in the order in which the
checker can follow them. -/
partial def explain (g : Graph) (c : Classes) (goals : List (Nat × Nat)) : List Link :=
  (goals.foldl (fun s (a, b) => connect a b s) {}).links.toList
where
  depth (t n : Nat) : Nat := let u := c.parent[t]!; if u == t then n else depth u (n + 1)
  /-- The lowest term that is above both `a` and `b`, which are this deep. -/
  meet (a m b n : Nat) : Nat :=
    if a == b then a
    else if m > n then meet c.parent[a]! (m - 1) b n
    else if m < n then meet a m c.parent[b]! (n - 1)
    else meet c.parent[a]! (m - 1) c.parent[b]! (n - 1)
  connect (a b : Nat) (s : Trace) : Trace :=
    if a == b then s
    else
      let top := meet a (depth a 0) b (depth b 0)
      climb b top (climb a top s)
  /-- The links on the way from `t` up to `top`. -/
  climb (t top : Nat) (s : Trace) : Trace :=
    if t == top then s
    else if s.few.contains t || !s.many.isEmpty && s.many.contains t then climb c.parent[t]! top s
    else
      let s := if s.few.size < 64 then { s with few := s.few.push t }
        else { s with many := s.many.insert t }
      let l := c.link[t]!
      let s := match l with
        | .congruence x y => all g.nodes[x]!.args g.nodes[y]!.args s
        | .swapped x y => all g.nodes[x]!.args g.nodes[y]!.args.reverse s
        | .field i k => connect (g.nodes[i]!.args.headD 0) k s
        | .argument x y _ => connect x y s
        | _ => s
      climb c.parent[t]! top { s with links := s.links.push l }
  all : List Nat → List Nat → Trace → Trace
    | a :: as, b :: bs, s => all as bs (connect a b s)
    | _, _, s => s

/-- The link between applications of one function to equal arguments. -/
def congruence (g : Graph) (c : Classes) (i j : Nat) : Link :=
  let same := (g.nodes[i]!.args.zip g.nodes[j]!.args).all fun (x, y) => c.root[x]! == c.root[y]!
  if same then .congruence i j else .swapped i j

/-- Look up an application, or add it. `at` is the length of the search's trail. The order of the factors
of a product does not matter, nor that of the sides of an equation. -/
def enter (g : Graph) (q : Equations) (i «at» : Nat) (c : Classes) : Nat × Classes :=
  let c := { c with work := c.work + 1 }
  let shape := q.shapes[i]!
  let head := g.head[i]!
  let key := if shape == 0 then none
    else
      let a := c.root[Shape.first shape]! + 1
      let b := if Shape.hasSecond shape then c.root[Shape.second shape]! + 1 else 0
      if b < a && Shape.isUnordered shape then Key.of? head b a else Key.of? head a b
  match key with
  | some key => match c.applications[key]? with
    | some j => (j, c)
    | none =>
      (i, { c with applications := c.applications.insert key i }.log «at» (.application key))
  | none =>
    let n := g.nodes[i]!
    let args := n.args.map (c.root[·]!)
    let key := (head, match n.op, args with
      | .mul, [a, b] | .eq, [a, b] => if a ≤ b then args else [b, a]
      | _, _ => args)
    match c.wide[key]? with
    | some j => (j, c)
    | none => (i, { c with wide := c.wide.insert key i }.log «at» (.wide key))

/-- What the selectors of terms that equal `k`, an application of a constructor, equal. -/
def fields (g : Graph) (q : Equations) (k : Nat) (terms : Array Nat) : List (Nat × Nat × Link) :=
  match g.nodes[k]! with
  | ⟨.construct d c, args⟩ =>
    terms.foldl (init := []) fun found t => q.users[t]!.foldl (init := found) fun found i =>
      match g.nodes[i]!.op with
      | .select e c' j => if c = c' ∧ d = e then (i, args[j]!, .field i k) :: found else found
      | _ => found
  | _ => []

/-- The nodes `distinct` with different arguments in two classes, by their roots, and the indices
of these arguments. -/
def clashes (c : Classes) (r r' : Nat) : List (Nat × Nat × Nat) :=
  (c.distinct.getD r []).flatMap fun (d, i) => (c.distinct.getD r' []).filterMap fun (e, j) =>
    if d == e && i != j then some (d, i, j) else none

/-- Whether terms with these roots cannot be equal, as they are arguments of a `distinct` that is
true. Returns that and their indices. -/
def apart (c : Classes) (doms : Array Dom) (r r' : Nat) : Option (Nat × Nat × Nat) :=
  (c.distinct.getD r []).findSome? fun (d, i) => (c.distinct.getD r' []).findSome? fun (e, j) =>
    if d == e && i != j && doms[d]!.itv.isTrue then some (d, i, j) else none

/-- Look for equations of a term that are false because of a `distinct`. -/
def refute (g : Graph) (q : Equations) (doms : Array Dom) (c : Classes) (t : Nat) : Classes :=
  q.equations[t]!.foldl (init := c) fun c e =>
    if doms[e]!.itv.isFalse then c
    else match g.nodes[e]! with
      | ⟨.eq, [a, b]⟩ => match c.apart doms c.root[a]! c.root[b]! with
        | some (d, i, j) => { c with found := c.found.push (.apart e d i j, e) }
        | none => c
      | _ => c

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
        parent := c.parent.set! a b, link := c.link.set! a l
        root := moved.foldl (fun r t => r.set! t big) c.root
        terms := c.terms.modify big (· ++ moved)
        work := c.work + moved.size }.log «at» (.merge small a b)
      -- What the terms have in common.
      match c.known[small]!, c.known[big]! with
      | some x, some y =>
        if doms[x]!.single? != doms[y]!.single? then c := { c with found := c.found.push (.same x y, x) }
      | some x, none =>
        let others := c.terms[big]!.take (c.terms[big]!.size - moved.size)
        c := { c with
          known := c.known.set! big (some x)
          found := others.foldl (fun f t => f.push (.same t x, t)) c.found }.log «at» (.known big)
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
        c := { c with built := c.built.set! big (some x) }.log «at» (.built big)
        rest := fields g q x others ++ rest
      | none, some y => rest := fields g q y moved ++ rest
      | none, none => pure ()
      -- Arguments of `distinct` in both classes, and equations that are false because of one.
      let (few, more) := (c.distinct[small]!, c.distinct[big]!)
      if !few.isEmpty || !more.isEmpty then
        for (d, i, j) in c.clashes small big do
          c := { c with found := c.found.push (.clash d i j, d) }
        c := { c with distinct := c.distinct.set! big (few ++ more) }
        for t in if few.isEmpty then moved else c.terms[big]! do c := c.refute g q doms t
      for t in moved do
        for e in q.equations[t]! do
          if let some (x, y) := q.sides g e then
            if c.root[x]! == c.root[y]! then
              if !(doms.getD e .any).itv.isTrue then
                c := { c with found := c.found.push (.equation e, e) }
            else
              -- It says the same as another one between these classes.
              let (other, c') := c.enter g q e «at»
              c := c'
              if other != e && c.root[other]! != c.root[e]! then
                rest := (e, other, c.congruence g e other) :: rest
        for i in q.users[t]! do
          let (other, c') := c.enter g q i «at»
          c := c'
          if other != i && c.root[other]! != c.root[i]! then
            rest := (i, other, c.congruence g i other) :: rest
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
    if let some (a, b) := q.sides g t then
      if q.member[a]! then
        match c.apart doms c.root[a]! c.root[b]! with
        | some (d, i, j) => return { c with found := c.found.push (.apart t d i j, t) }
        | none => new := (a, b, .equation t) :: new
  if d.itv.isTrue || d.itv.isFalse then
    if d.itv.isTrue then
      if let ⟨.distinct, args⟩ := g.nodes[t]! then
        for a in args do
          for u in c.terms[c.root[a]!]! do c := c.refute g q doms u
    for i in q.branches[t]! do
      if !q.member[i]! then continue
      if let ⟨.ite, [_, a, b]⟩ := g.nodes[i]! then
        new := (i, if d.itv.isTrue then a else b, .branch i) :: new
  if q.member[t]! || q.compares g t then
    let r := c.root[t]!
    match d.single?, g.sorts[t]! with
    | some n, some s =>
      match c.known[r]! with
      | some x => if doms[x]!.single? != some n then c := { c with found := c.found.push (.same t x, t) }
      | none =>
        c := { c with
          known := c.known.set! r (some t)
          found := c.terms[r]!.foldl (fun f u => if u == t then f else f.push (.same u t, u)) c.found
          }.log «at» (.known r)
      if !(d matches .oneOf ..) && !q.users[t]!.isEmpty then
        match c.values[(s, n)]? with
        | some u => new := (t, u, .value t u) :: new
        | none => c := { c with values := c.values.insert (s, n) t }.log «at» (.value (s, n))
    | _, _ =>
      if d != .any && c.terms[r]!.size ≤ maxShared then
        for u in c.terms[r]! do
          if u != t && doms[u]!.meet d != doms[u]! then
            c := { c with found := c.found.push (.same u t, u) }
  return c.merge g q doms «at» new

/-- Look at a term for the first time in a cell. -/
def meetTerm (g : Graph) (q : Equations) (doms : Array Dom) («at» i : Nat) (c : Classes) :
    Classes := Id.run do
  let mut c := c
  if let ⟨.eq, [a, b]⟩ := g.nodes[i]! then
    if q.member[a]! && c.root[a]! == c.root[b]! && !doms[i]!.itv.isTrue then
      c := { c with found := c.found.push (.equation i, i) }
    if q.member[a]! && !doms[i]!.itv.isFalse then
      if let some (d, j, k) := c.apart doms c.root[a]! c.root[b]! then
        c := { c with found := c.found.push (.apart i d j k, i) }
  if g.nodes[i]!.op.isFunction || g.isProduct i || q.compares g i then
    let (other, c') := c.enter g q i «at»
    c := c'
    if other != i then c := c.merge g q doms «at» [(i, other, c.congruence g i other)]
  match g.nodes[i]! with
  | ⟨.construct .., _⟩ => c := c.merge g q doms «at» (fields g q i c.terms[c.root[i]!]!)
  | ⟨.select .., [t]⟩ =>
    if let some k := c.built[c.root[t]!]! then
      c := c.merge g q doms «at» ((fields g q k #[t]).filter (·.1 == i))
  | ⟨.distinct, args⟩ =>
    for (j, a) in (List.range args.length).zip args do
      let r := c.root[a]!
      for (d, k) in c.distinct[r]! do
        if d == i && k != j then c := { c with found := c.found.push (.clash i k j, i) }
      c := { c with distinct := c.distinct.modify r ((i, j) :: ·) }.log «at» (.distinct r)
  | _ => pure ()
  return c.visit g q doms «at» i

/-- Look at everything that has changed, and at what is new. `trail` is that of the search. -/
def update (g : Graph) (q : Equations) (doms : Array Dom) (trail : Array Entry) (c : Classes) : Classes :=
  Id.run do
    let c := go c.seen c
    let pending := c.pending
    let mut c := { c with pending := #[] }
    for i in pending do c := c.meetTerm g q doms trail.size i
    return { c with seen := trail.size }
where
  go (k : Nat) (c : Classes) : Classes :=
    if h : k < trail.size then go (k + 1) (c.visit g q doms (k + 1) trail[k].term) else c

end Classes

end Eremos.Cover
