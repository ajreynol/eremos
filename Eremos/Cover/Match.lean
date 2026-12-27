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

/-- `marks` has the relevant terms, and `byHead` those that are not constants for each operator,
by its first node. -/
def ofCell (graph : Graph) (doms : Array Dom) (classes : Classes) (marks : Array (Nat × Nat))
    (byHead : Array (Array Nat)) : View :=
  let ofSort := Thunk.mk fun _ => Id.run do
    let mut ofSort := {}
    let mut seen : Std.HashSet Nat := {}
    let early := (marks.toList.map (·.2)).mergeSort fun a b =>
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
    (v.doms[a]!.samePoint v.doms[b]! && v.graph.sorts[a]! == v.graph.sorts[b]!)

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

/-! ## Matching

An operator is a relation between the classes of a term and of its arguments. A pattern is a join of
such relations, and a match is a tuple of each.

Little of that changes from one round to the next. So the relations are kept, and each tuple knows
since when it has been there. A pattern only looks for matches with a tuple that was not there when
it was matched before (as in Datalog). What it found then waits in a pool, until it says something
new.
-/

/-- The term for each variable plus one, or `0`. -/
abbrev Found := Array Nat

/-- The most matches to follow for one pattern. -/
def maxMatches : Nat := 5000

/-- An application that matters in the cell. -/
structure Tuple where
  /-- The class of the term, and then those of its arguments (`View.code`). -/
  codes : Array Nat
  /-- One of the terms. It stays the same, because the matches that were found have its
  arguments. -/
  term : Nat
  /-- The round since which this term has had these classes. -/
  since : Nat
deriving Inhabited

structure Relation where
  tuples : Array Tuple := #[]
  /-- The places of the tuples. -/
  index : Std.HashMap (Array Nat) Nat := {}
  /-- For the term and each argument, the places of the tuples that have each class there. -/
  columns : Array (Option (Std.HashMap Nat (Array Nat))) := #[]
  /-- The places of the tuples that are new. -/
  fresh : Array Nat := #[]
  /-- The lowest and the highest `since`. -/
  oldest : Nat := 0
  newest : Nat := 0
  /-- When this was worked out last. -/
  round : Nat := 0
deriving Inhabited

/-- Something that can be looked up in the cell. -/
inductive Check where
  | value (t : Nat) (b : Bool)
  | within (t : Nat) (d : Dom)
  | same (a b : Nat)
deriving Inhabited

def Check.holds (v : View) : Check → Bool
  | .value t true => v.doms[t]!.itv.isTrue
  | .value t false => v.doms[t]!.itv.isFalse
  | .within t d => v.doms[t]!.subset d
  | .same a b => v.same a b

/-- Later than all rounds and generations. -/
def unknownRound : Nat := 1000000000

/-- A match that has said nothing new so far. -/
structure Pooled where
  found : Found
  generation : Nat
  /-- How many matches were found before. -/
  number : Nat := 0
  /-- As long as these hold, the instance is true. If there are none, this is not known. -/
  why : List Check := []
deriving Inhabited

/-- What is known of the matches for one pattern of a quantifier. -/
structure Progress where
  /-- When it was matched last. -/
  round : Nat := 0
  /-- Its terms without variables, and the classes that they had then. -/
  grounds : List (Nat × Nat) := []
  /-- All matches that were found, and how many there have been. -/
  known : Std.HashSet Found := {}
  found : Nat := 0
  /-- Those without an instance. -/
  pool : Array Pooled := #[]
  /-- Those of later generations, which have not been looked at, and the least of these. -/
  waiting : Array Pooled := #[]
  least : Nat := unknownRound
  /-- How many of the instances of the quantifier were taken out of the pool. -/
  made : Nat := 0
  /-- What the instances say, if that was needed. -/
  parts : Option (Array Part × Arg) := none
deriving Inhabited

/-- What is kept from one round to the next. -/
structure Matching where
  steps : Nat := 0
  /-- How many instances were looked at, and how many of them the cell had already. -/
  tried : Nat := 0
  repeated : Nat := 0
  round : Nat := 0
  /-- By the first node with the operator. -/
  relations : Array Relation := #[]
  /-- For each term, the place of the tuple with its classes in the relation, plus one. -/
  places : Array Nat := #[]
  /-- The round before which something about the applications of a function changed for the last time, by the first
  node with the operator. For other operators, this is `unknownRound`. -/
  changed : Array Nat := #[]
  /-- By quantifiers and the numbers of their patterns. -/
  progress : Array (Array Progress) := #[]
deriving Inhabited

abbrev MatchM := StateM Matching

/-- Change an entry of an array that has `default` for all that are missing. -/
def put {α : Type} [Inhabited α] (a : Array α) (i : Nat) (x : α) : Array α :=
  if i < a.size then a.set! i x else (a ++ Array.replicate (max (i + 1 - a.size) a.size) default).set! i x

/-- Take out what is known of the matches for a pattern, so that it is updated in place. -/
def takeProgress (q number : Nat) : MatchM Progress := modifyGet fun s =>
  let all := s.progress
  let s := { s with progress := #[] }
  let row := all.getD q #[]
  let all := put all q #[]
  let p := row.getD number {}
  (p, { s with progress := put all q (put row number {}) })

def putProgress (q number : Nat) (p : Progress) : MatchM Unit := modify fun s =>
  let all := s.progress
  let s := { s with progress := #[] }
  let row := all.getD q #[]
  let all := put all q #[]
  { s with progress := put all q (put row number p) }

namespace View

/-- A number for the class of a term. Terms with the same number as value have the same one. -/
def code (v : View) (t : Nat) : Nat :=
  match v.doms[t]!.point? with
  | none => 2 * v.root t
  | some n =>
    -- The value of an atom changes often, so its class is only that of the value for arguments.
    if v.graph.sorts[t]! == some .bool then
      2 * ((v.classes.values[(Srt.bool, Dom.Single.int n)]?).elim (v.root t) v.root)
    else if 0 ≤ n then 4 * n.toNat + 1 else 4 * (-n).toNat + 3

/-- The number for the class of an application. That of an atom does not depend on its value. -/
def ownCode (v : View) (t : Nat) : Nat :=
  if v.graph.sorts[t]! == some .bool then 2 * v.root t else v.code t

def codes (v : View) (t : Nat) : Array Nat :=
  v.graph.nodes[t]!.args.foldl (fun codes a => codes.push (v.code a)) #[v.ownCode t]

/-- Whether these are the codes of a term. -/
def hasCodes (v : View) (t : Nat) (codes : Array Nat) : Bool :=
  let rec go (k : Nat) : List Nat → Bool
    | [] => true
    | a :: rest => v.code a == codes[k]! && go (k + 1) rest
  v.ownCode t == codes[0]! && go 1 v.graph.nodes[t]!.args

end View

/-- The relation of an operator in this round. That of a function is as it was if nothing about its applications has
changed. -/
def relationOf (v : View) (head : Nat) : MatchM Relation := do
  let old := (← get).relations.getD head {}
  let round := (← get).round
  if old.round == round || (old.round != 0 && (← get).changed.getD head unknownRound ≤ old.round) then return old
  let terms := v.byHead[head]!
  modify fun s => { s with steps := s.steps + terms.size }
  let places ← modifyGet fun s =>
    let count := v.graph.nodes.size
    (s.places ++ Array.replicate (count - s.places.size) 0, { s with places := #[] })
  -- Which tuples still have their term with the same classes. Most have.
  let mut hit := Array.replicate old.tuples.size false
  let mut count := 0
  let mut same := true
  for u in terms do
    let i := places[u]!
    if i == 0 || i > old.tuples.size then same := false
    else
      let t := old.tuples[i - 1]!
      if !v.hasCodes u t.codes then same := false
      else if t.term == u then
        hit := hit.set! (i - 1) true
        count := count + 1
  if same && count == old.tuples.size then
    let new := { old with round, fresh := #[] }
    modify fun s => { s with places, relations := put s.relations head new }
    return new
  let mut places := places
  let mut r : Relation := { round, oldest := round }
  for u in terms do
    let i := places[u]!
    let old? := if i == 0 then none else old.tuples[i - 1]?.filter fun t => v.hasCodes u t.codes
    let codes := match old? with
      | some t => t.codes
      | none => v.codes u
    if let some i := r.index[codes]? then
      places := places.set! u (i + 1)
      continue
    let i := r.tuples.size
    -- The numbers of classes are used again, so equal codes do not make it the same tuple.
    let t : Tuple := match old.index[codes]? with
      | some j => if hit[j]! then old.tuples[j]! else { codes, term := u, since := round }
      | none => { codes, term := u, since := round }
    places := places.set! u (i + 1)
    r := { r with
      tuples := r.tuples.push t, index := r.index.insert codes i
      fresh := if t.since == round then r.fresh.push i else r.fresh
      oldest := min r.oldest t.since, newest := max r.newest t.since }
  let new := { r with columns := .replicate (r.tuples[0]?.elim 0 (·.codes.size)) none }
  modify fun s => { s with places, relations := put s.relations head new }
  return new

/-- The places of the tuples with a class in a column. -/
def placesOf (v : View) (head column code : Nat) : MatchM (Array Nat) := do
  let r ← relationOf v head
  if let some (some places) := r.columns[column]? then return places.getD code #[]
  let mut places : Std.HashMap Nat (Array Nat) := {}
  for (t, i) in r.tuples.zipIdx do
    places := places.alter t.codes[column]! fun is => some ((is.getD #[]).push i)
  let r := { r with columns := r.columns.set! column (some places) }
  modify fun s => { s with
    steps := s.steps + r.tuples.size, relations := put s.relations head r }
  return places.getD code #[]

/-- Which tuples to use, by when they were there. -/
inductive Age where
  | any
  | upTo (round : Nat)
deriving Inhabited

/-- The classes in the slots plus one, or `0`, and the terms for the variables. -/
structure Binding where
  slots : Array Nat
  found : Found
deriving Inhabited

/-- Use a tuple for an atom, if they agree. -/
def Binding.meet (v : View) (vars : List (Nat × Srt)) (atom : Atom) (t : Tuple) (b : Binding) :
    Option Binding := Id.run do
  let mut b := b
  for k in [0:atom.places.size] do
    let code := t.codes[k]!
    match atom.places[k]! with
    | .ground u => if v.code u != code then return none
    | .slot i =>
      let now := b.slots[i]!
      if now == 0 then
        b := { b with slots := b.slots.set! i (code + 1) }
        if i < b.found.size && k > 0 then
          let u := v.graph.nodes[t.term]!.args.getD (k - 1) 0
          if (vars[i]?).map (·.2) != v.graph.sorts[u]! then return none
          b := { b with found := b.found.set! i (u + 1) }
      else if now != code + 1 then return none
  return some b

/-- The places of the tuples that an atom can use, or `none` if these can be all. -/
def candidates (v : View) (atom : Atom) (b : Binding) : MatchM (Option (Array Nat)) := do
  let mut best : Option (Array Nat) := none
  for k in [0:atom.places.size] do
    let code := match atom.places[k]! with
      | .ground u => v.code u + 1
      | .slot i => b.slots[i]!
    if code == 0 then continue
    let places ← placesOf v atom.head k (code - 1)
    if places.isEmpty then return some #[]
    if best.all (places.size < ·.size) then best := some places
  return best

/-- All ways to choose a tuple for each atom, starting with the one that has the fewest. -/
partial def join (v : View) (vars : List (Nat × Srt)) (atoms : List (Atom × Age)) (b : Binding)
    (all : Array Found) : MatchM (Array Found) := do
  if all.size > maxMatches then return all
  match atoms with
  | [] => return all.push b.found
  | (first, age) :: rest =>
    let mut best := (first, age, ← candidates v first b)
    let mut others := []
    for (atom, age) in rest do
      let new ← candidates v atom b
      let less : Bool := match new, best.2.2 with
        | some is, some js => is.size < js.size
        | some _, none => true
        | none, _ => false
      if less then
        others := (best.1, best.2.1) :: others
        best := (atom, age, new)
      else others := (atom, age) :: others
    let (atom, age, places) := best
    let tuples := (← relationOf v atom.head).tuples
    let count := (places.map (·.size)).getD tuples.size
    modify fun s => { s with steps := s.steps + count + 1 }
    let mut all := all
    for k in [0:count] do
      let t := tuples[(places.map (·[k]!)).getD k]!
      if let .upTo round := age then
        if t.since > round then continue
      if let some b := b.meet v vars atom t then all ← join v vars others b all
    return all

/-- The matches of a pattern with some tuple that was not there after round `last`. -/
def newMatches (v : View) (plan : Plan) (last : Nat) : MatchM (Array Found) := do
  let mut relations := #[]
  for atom in plan.atoms do relations := relations.push (← relationOf v atom.head)
  let start : Binding :=
    { slots := .replicate plan.slots 0, found := .replicate plan.vars.length 0 }
  let mut all := #[]
  for (atom, j) in plan.atoms.zipIdx do
    let r := relations[j]!
    if r.newest > last then
      -- Those before use old tuples, so that no match is found twice.
      let others := plan.atoms.toList.zipIdx.filterMap fun (other, i) =>
        if i == j then none else some (other, if i < j then .upTo last else .any)
      let count := if last + 1 == r.round then r.fresh.size else r.tuples.size
      modify fun s => { s with steps := s.steps + count }
      for k in [0:count] do
        let t := r.tuples[if last + 1 == r.round then r.fresh[k]! else k]!
        if t.since > last then
          if let some b := start.meet v plan.vars atom t then all ← join v plan.vars others b all
    if r.oldest > last then break
  return all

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

/-- What is known of the parts of an instance, as far as they were needed. -/
abbrev Memo := Array (Option Value)

def valueIn (v : View) (found : Found) (memo : Memo) : Arg → Value
  | .ground t => { term := some t, dom := v.doms[t]! }
  | .var i => match found.getD i 0 with
    | 0 => {}
    | t + 1 => { term := some t, dom := v.doms[t]! }
  | .part i => (memo.getD i none).getD {}

partial def evaluate (v : View) (parts : Array Part) (found : Found) (a : Arg) :
    StateM Memo Value := do
  let .part i := a | return valueIn v found #[] a
  if let some (some x) := (← get)[i]? then return x
  let p := parts[i]!
  let go := evaluate v parts found
  let x ← match p.op, p.args with
    | .forall .., _ | .witness .., _ => pure {}
    | .not, [b] =>
      let x ← go b
      if x.dom.itv.isFalse then pure { dom := .bool true }
      else if x.dom.itv.isTrue then pure { dom := .bool false }
      else pure (apply p [x])
    | .and, [b, c] =>
      let x ← go b
      if x.dom.itv.isFalse then pure { dom := .bool false }
      else
        let y ← go c
        if y.dom.itv.isFalse then pure { dom := .bool false }
        else if x.dom.itv.isTrue && y.dom.itv.isTrue then pure { dom := .bool true }
        else pure (apply p [x, y])
    | .or, [b, c] =>
      let x ← go b
      if x.dom.itv.isTrue then pure { dom := .bool true }
      else
        let y ← go c
        if y.dom.itv.isTrue then pure { dom := .bool true }
        else if x.dom.itv.isFalse && y.dom.itv.isFalse then pure { dom := .bool false }
        else pure (apply p [x, y])
    | .ite, [c, b, d] =>
      let x ← go c
      if x.dom.itv.isTrue then go b
      else if x.dom.itv.isFalse then go d
      else pure (apply p [x, ← go b, ← go d])
    | _, args => pure (apply p (← args.mapM go))
  modify (·.set! i (some x))
  return x
where
  /-- The rules say what follows for a term from what is known of its arguments. -/
  apply (p : Part) (args : List Value) : Value := Id.run do
    let function := p.op matches .apply .. | .read | .write | .singleton | .setOp _ | .member
    let mut dom : Dom := .any
    if !function then
      let get (j : Nat) : Dom := if j == 0 then .any else (args[j - 1]?.map (·.dom)).getD .any
      for (j, d) in implied get 0 ⟨p.op, List.range' 1 args.length⟩ do
        if j == 0 then dom := dom.meet d
    let some terms := args.mapM (·.term) | return { dom }
    if p.op == .eq then
      if let [a, b] := terms then
        if v.same a b then return { dom := .bool true }
        if v.different a b then return { dom := .bool false }
    let known := if function then v.classes.application? p.head (terms.map v.root)
      else v.graph.index[(⟨p.op, terms⟩ : Node)]?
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

/-- Why a term of an instance has a Boolean value, if there is a simple reason. -/
partial def whyValue (v : View) (parts : Array Part) (found : Found) (memo : Memo) (a : Arg)
    (b : Bool) : Option (List Check) := do
  let x := value a
  if let some t := x.term then
    if v.doms[t]!.point? == some (if b then 1 else 0) then return .value t b :: (← links a)
  let .part i := a | none
  let p := parts[i]!
  let has (c : Arg) (b : Bool) : Bool := (value c).dom.point? == some (if b then 1 else 0)
  match p.op, p.args with
  | .not, [c] => go c !b
  | .and, [c, d] | .or, [c, d] =>
    if (p.op matches .and) == b then return (← go c b) ++ (← go d b)
    if has c b then go c b else if has d b then go d b else none
  | .ite, [c, d, e] =>
    if has c true then return (← go c true) ++ (← go d b)
    if has c false then return (← go c false) ++ (← go e b)
    none
  | .eq, [c, d] =>
    if let (some t, some u) := ((value c).term, (value d).term) then
      if b && v.same t u then return .same t u :: (← links c) ++ (← links d)
      if !b && !v.doms[t]!.disjoint v.doms[u]! then none
    return (← bounds c) ++ (← bounds d)
  | _, args => args.foldlM (fun all c => return (← bounds c) ++ all) []
where
  value (a : Arg) : Value := valueIn v found memo a
  go (a : Arg) (b : Bool) : Option (List Check) := whyValue v parts found memo a b
  /-- Why the domain of a term is no larger. -/
  bounds (a : Arg) : Option (List Check) := do
    let x := value a
    if let some t := x.term then return .within t v.doms[t]! :: (← links a)
    let .part i := a | return []
    let p := parts[i]!
    if p.op matches .eq | .not | .and | .or then
      if let some n := x.dom.point? then return ← go a (n != 0)
    if let ⟨.ite, _, [c, d, e]⟩ := p then
      if (value c).dom.itv.isTrue then return (← go c true) ++ (← bounds d)
      if (value c).dom.itv.isFalse then return (← go c false) ++ (← bounds e)
    p.args.foldlM (fun all c => return (← bounds c) ++ all) []
  /-- Why a term of the instance equals the one that is known for it. -/
  links (a : Arg) : Option (List Check) := do
    let .part i := a | return []
    let t ← (value a).term
    if let ⟨.ite, _, [c, d, e]⟩ := parts[i]! then
      if (value c).dom.itv.isTrue then return (← go c true) ++ (← links d)
      if (value c).dom.itv.isFalse then return (← go c false) ++ (← links e)
    let mut all := []
    for (c, u) in parts[i]!.args.zip v.graph.nodes[t]!.args do
      let w ← (value c).term
      all := (← links c) ++ if w == u then all else .same w u :: all
    return all

/-- Whether a pattern still matches with these terms. -/
def stillMatches (v : View) (plan : Plan) (found : Found) : MatchM Bool := do
  let slots := (Array.range plan.slots).map fun i => match found.getD i 0 with
    | 0 => 0
    | t + 1 => v.code t + 1
  return !(← join v plan.vars (plan.atoms.toList.map (·, .any)) { slots, found } #[]).isEmpty

/-- Whether matching a pattern again finds nothing (`matches_`): all that it looks at is as it was, and all matches in
the pool are still true. -/
def isIdle (v : View) (plan : Plan) (q number made : Nat) (limit : Option Nat) : MatchM Bool := do
  let some p := (← get).progress[q]?.bind (·[number]?) | return false
  if p.round == 0 || (if let some n := limit then p.least < n else !p.waiting.isEmpty) then return false
  if p.made != made || !p.grounds.all (fun (t, code) => v.code t == code) then return false
  for a in plan.atoms do
    if (← relationOf v a.head).newest > p.round then return false
  if p.pool.any fun x => x.why.isEmpty || !x.why.all (·.holds v) then return false
  modify fun s => { s with steps := s.steps + p.pool.size }
  return true

/-- The instances of a quantifier that say something new in the cell. Without `patterns`,
these are for all terms of the right sorts. If there is a `limit`, then only for generations below it. -/
def matches_ (v : View) (usePatterns : Bool) (limit : Option Nat) (q : Nat) : MatchM (Array Match) := do
  let g := v.graph
  let isEarly (generation : Nat) : Bool := limit.all (generation < ·)
  -- Those that are found last are looked at first.
  let inOrder (all : Array Pooled) : Array Pooled := (all.toList.mergeSort fun x y => x.number ≤ y.number).toArray
  -- If there is no pattern, then it is better to look for a counterexample first.
  let plans := if usePatterns then g.plans.getD q [] else [g.plan q []]
  let mut all := #[]
  -- The instances that there are already.
  let mut made : Option (Std.HashSet (List Nat)) := none
  let mut next := 0
  for plan in plans do
    let number := next
    next := number + 1
    -- Most quantifiers have no term for some operator.
    if plan.atoms.any fun a => v.byHead[a.head]!.isEmpty then continue
    if usePatterns && plan.pattern.isEmpty then continue
    let instances := g.instances.getD q #[]
    let round := (← get).round
    let mut p : Progress := {}
    let mut pool := #[]
    if plan.complete && usePatterns then
      if ← isIdle v plan q number instances.size limit then continue
      p ← takeProgress q number
      let grounds := plan.atoms.foldl (init := []) fun codes a => a.places.foldl (init := codes)
        fun codes place => match place with
          | .ground t => (t, v.code t) :: codes
          | .slot _ => codes
      let new ← newMatches v plan (if grounds == p.grounds then p.round else 0)
      pool := p.pool
      p := { p with pool := #[], grounds }
      if limit.all (p.least < ·) && !p.waiting.isEmpty then
        let (early, waiting) := p.waiting.partition fun x => isEarly x.generation
        pool := inOrder (pool ++ early)
        p := { p with waiting, least := waiting.foldl (fun n x => min n x.generation) unknownRound }
      if p.made < instances.size then
        let some_ := (instances.extract p.made instances.size).foldl (init := {})
          fun (s : Std.HashSet Found) i => s.insert (i.terms.map (· + 1)).toArray
        pool := pool.filter (!some_.contains ·.found)
        p := { p with made := instances.size }
      if new.size ≤ maxMatches then p := { p with round }
      for found in new do
        unless p.known.contains found do
          let generation := found.foldl (fun n t => max n g.generation[t - 1]!) 0
          p := { p with known := p.known.insert found }
          let x := { found, generation, number := p.found }
          p := { p with found := p.found + 1 }
          if isEarly generation then pool := pool.push x
          else p := { p with waiting := p.waiting.push x, least := min p.least generation }
    else
      let occurs := g.free[plan.body]!.contains
      let matched ← if plan.pattern.isEmpty then pure #[.replicate plan.vars.length 0]
        else newMatches v plan 0
      let mut completed := []
      for f in matched do completed := (← complete v plan.vars occurs f) ++ completed
      for found in completed do
        -- Without a pattern, there is less reason to think that an instance is useful.
        let least := if plan.complete then 0 else 1
        let generation := found.foldl (init := 0) fun n t =>
          if t == 0 then n else max n g.generation[t - 1]!
        pool := pool.push { found, generation := generation + least }
    let mut gone := false
    -- Those that were found last come first. Of matches with equal terms, only one is used.
    for k in [0:pool.size] do
      let k := pool.size - 1 - k
      let x := pool[k]!
      if !isEarly x.generation then continue
      if !x.why.isEmpty && x.why.all (·.holds v) then continue
      if p.parts.isNone then p := { p with parts := some (g.parts plan) }
      let (parts, whole) := p.parts.getD default
      let (now, memo) := (evaluate v parts x.found whole).run (.replicate parts.size none)
      modify fun s => { s with steps := s.steps + parts.size, tried := s.tried + 1 }
      if now.dom.itv.isTrue then
        let why := (whyValue v parts x.found memo whole true).getD []
        pool := pool.set! k { x with why }
        continue
      if plan.complete && usePatterns then
        unless ← stillMatches v plan x.found do
          p := { p with known := p.known.erase x.found }
          pool := pool.set! k { x with found := #[] }
          gone := true
          continue
      let terms := x.found.toList.map fun t => if t == 0 then none else some (t - 1)
      let key := terms.map fun t => (t.map fun t => v.root t + 1).getD 0
      if made.isNone then
        made := some <| instances.foldl (init := {}) fun s i =>
          s.insert (i.terms.map fun t => v.root t + 1)
      let old := made.getD {}
      -- Where any term will do, there is no use in another one.
      if old.contains key || key.contains 0 && old.any fun terms =>
          (key.zip terms).all fun (k, t) => k == 0 || k == t then
        modify fun s => { s with repeated := s.repeated + 1 }
        continue
      made := made.map (·.insert key)
      all := all.push
        { quantifier := q, terms, generation := x.generation, refutes := now.dom.itv.isFalse }
    modify fun s => { s with steps := s.steps + pool.size }
    if plan.complete && usePatterns then
      if gone then pool := pool.filter (!·.found.isEmpty)
      putProgress q number { p with pool }
  return all

end Eremos.Cover
