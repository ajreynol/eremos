import Eremos.Cover.Arithmetic
import Eremos.Cover.Classes
import Eremos.Cover.Heap
import Eremos.Cover.Match
import Eremos.Cover.Nonlinear
import Eremos.Cover.Project
import Eremos.Cover.Strings
import Eremos.Engine

/-!
# Searching for a model or a refutation

Starts from the cell in which the assertions are true, shrinks it by the rules, and
splits it on a term when nothing more follows. When a cell is refuted, the search
works out which facts were needed, and learns the cover that says they cannot all
hold. That refutes many other cells at the same time.

When a cell cannot be refuted, the search can ask for more terms (`Request`): instances of
quantifiers, or an equation to split on. It then goes on in a graph that has them, and
keeps what it has learned.

When there is nothing more to ask for, the terms have values, and it is left to find out whether
the quantifiers hold in that model. This is a search of the same kind, for values for which one of
them is false (`counterexamples`). They give the next instance. If there are none, the refutation
says that the model is right.

**The search knows no theory.** It explains a deduction by repeating the rule with
fewer facts, and keeping those without which it no longer follows. So a new operator
needs a rule, and nothing here.

Nothing in this file is proven. Its steps are checked, and so are its models.
-/

namespace Eremos.Cover

/-- One change of a term's domain. -/
structure Entry where
  term : Nat
  /-- The domain before. -/
  old : Dom
  /-- The previous entry for the term plus one, or `0`. -/
  previous : Nat
  /-- Why it was changed, or `none` if it was a guess, or if there is a `goal`. -/
  reason : Option Reason
  /-- What followed from equal terms. The links between these are only worked out for a conflict.
  They are the same later, because the path between two terms does not change while there is one. -/
  goal : Option Goal := none
  level : Nat
  /-- What it follows from holds at this level already. That can be lower than `level` if it was not
  looked at there. It is at least that of the previous entry. -/
  basis : Nat
deriving Inhabited

/-- Facts that cannot all hold. -/
structure Conflict where
  facts : List (Nat × Dom)
  /-- The reason that shows it. -/
  hint : Option Reason := none

structure Context where
  graph : Graph := {}
  /-- The problem with the nodes of the graph. -/
  problem : Problem
  sorts : Array (Option Srt) := #[]
  /-- The nodes with a rule that each node is an argument of, without those that have variables. -/
  users : Array (Array Nat) := #[]
  /-- The constants that are integers. -/
  numbers : Array Nat := #[]
  /-- Bounds further from `0` than this are ignored. Otherwise `x * x < x` would make
  them grow without end. -/
  greatest : Nat := 1
  arithmetic : Arithmetic := {}
  equations : Equations := {}
  linears : Array Linear := #[]
  /-- The nodes from here on are not in the original problem. The search does not split
  on them, except for `comparisons`. -/
  added : Nat
  /-- An equality `a = b` with the nodes `a ≤ b` and `b ≤ a`, for each one of numbers. -/
  comparisons : Array (Nat × Nat × Nat) := #[]
  /-- The equations between terms of datatypes. -/
  structural : Array Nat := #[]
  /-- The terms of datatypes whose constructors have no fields. -/
  enumerated : Array Nat := #[]
  /-- The divisions by terms. -/
  divisions : Array Nat := #[]
  /-- The bit-vectors, and the terms with arguments that are bit-vectors. -/
  words : Array Nat := #[]
  /-- Whether there are no products of terms. -/
  linear : Bool := true
  /-- Whether to split only on terms that decide whether an assertion holds. In a problem
  with quantifiers, most terms do not matter in most cells. -/
  justify : Bool := false
  /-- Whether terms may be added. -/
  rich : Bool
  /-- Whether terms may be added for functions and quantifiers. -/
  grows : Bool := rich

/-- Terms to add. -/
inductive Request where
  | instance (m : Match)
  /-- Instances that show that a quantifier is false. -/
  | refute (q : Nat)
  /-- The instance for a counterexample, which gives the variables `vars` of `q` values. It has terms
  with exactly these if `exact`, and otherwise the terms that are chosen for some. -/
  | counter (c : Counter) (q : Nat) (vars : List Nat) (exact : Bool) (chosen : Std.HashMap Nat Nat)
  /-- An equation to split on. -/
  | equation (a b : Nat)
  /-- What the constructor with index `c` builds from the fields of `x`. -/
  | unfold (x c : Nat)
  /-- The element that the node `w` writes. -/
  | written (w : Nat)
  /-- The element at the index `j` of what `w` writes, because of the node `r`. -/
  | kept (w j r : Nat)
  /-- What the node `r` reads, in the array `t`, which is equal and has a value. -/
  | known (t r : Nat)
  /-- Where the arrays in the equation `e` differ. -/
  | difference (e : Nat)
  /-- The product of two integers. -/
  | product (a b : Nat)
  /-- The product of `b` and that of the terms in `m`. -/
  | factor (b : Nat) (m : Monomial)
  /-- A sum of integers, to split on its value. -/
  | sum (x : Linear)
  /-- The division `i`, by a number that its divisor equals. -/
  | divide (i : Nat) (k : Int)
  /-- A position at which the sides of a false equation differ. -/
  | witness (e : Nat)
  /-- The highest position at which the sides of the comparison `i` differ. -/
  | order (i : Nat)
  /-- The bit of `u` at the position `j`, because of the node `i`. -/
  | bit (i u j : Nat)
  /-- What the bit that the node `n` stands for is in the term `t`, which is built from the one
  that has it. -/
  | lift (t n : Nat)
  /-- The bit of the other side of the equation `e` at the position of the node `n`. -/
  | transfer (e n : Nat)
  /-- Whether the positions of two bits of one term are equal. -/
  | collide (n m : Nat)
  /-- More about strings. -/
  | text (need : TextNeed)
deriving Inhabited

/-- What was added to the search at one time. -/
structure Batch where
  /-- The level at which it was last looked at. When the search goes back to a lower one, that
  has been undone, and it is looked at again. -/
  level : Nat := 0
  /-- Nodes whose rules have to be applied. -/
  nodes : Array Nat := #[]
  covers : Array Nat := #[]
  /-- Terms whose classes may be affected. -/
  terms : Array Nat := #[]
  bounds : Array Cause := #[]
deriving Inhabited

def Batch.append (b c : Batch) : Batch := { b with
  nodes := b.nodes ++ c.nodes, covers := b.covers ++ c.covers
  terms := b.terms ++ c.terms, bounds := b.bounds ++ c.bounds }

inductive Outcome where
  | done (r : Claim)
  | grow (requests : List Request)
  /-- Nothing is left to do but to find out whether the quantifiers hold in this model. -/
  | examine (b : Build)
deriving Inhabited

structure Search where
  doms : Array Dom := #[]
  /-- The domains at level `0`. -/
  root : Array Dom := #[]
  /-- The last entry for each term plus one, or `0`. -/
  last : Array Nat := #[]
  trail : Array Entry := #[]
  /-- The length of the trail at the start of each level above `0`. -/
  levels : Array Nat := #[]
  covers : Array (Array (Nat × Dom)) := #[]
  /-- The covers to look at when a term's domain has no value in common with one of
  their members any more. -/
  watches : Array (Array (Nat × Dom)) := #[]
  /-- Terms whose watched covers have to be looked at. -/
  terms : Array Nat := #[]
  /-- Nodes whose rules have to be applied. -/
  nodes : Array Nat := #[]
  /-- The covers with fewer than two members that have to be looked at. -/
  units : Array Nat := #[]
  /-- What was added above level `0`, those looked at at higher levels last. -/
  batches : Array Batch := #[]
  waiting : Array Bool := #[]
  /-- How often each term has changed since the last split. -/
  changes : Array Nat := #[]
  changed : Array Nat := #[]
  /-- What is deduced may follow from what held before the last guess. -/
  late : Bool := false
  /-- `follow` was done in this cell, with these terms. -/
  followed : Bool := false
  conflict : Option Conflict := none
  heap : Heap := .ofSize 0
  bump : Float := 1
  /-- The last value of each Boolean. -/
  phase : Array Bool := #[]
  /-- The facts that explain a conflict, by the entry that established each. -/
  needed : Array Dom := #[]
  steps : Array Step := #[]
  work : Nat := 0
  conflicts : Nat := 0
  bounds : Bounds := {}
  classes : Classes := {}
  /-- The terms that matter for why the assertions hold. -/
  relevant : Array Bool := #[]
  /-- The relevant terms, with the length of the trail when they were found. -/
  marks : Array (Nat × Nat) := #[]
  /-- Those that are not constants, by the first node with the same operator. -/
  byHead : Array (Array Nat) := #[]
  /-- The nodes that were added, with others. They matter if these do. For an instance, that is
  the quantifier. -/
  added : Array Wanted := #[]
  /-- How many assertions and how many elements of `added`, from the first on, have nothing left to
  split on. -/
  settled : Nat × Nat := (0, 0)
  /-- The former values of `settled`, with the length of the trail when they changed. -/
  unsettled : Array (Nat × Nat × Nat) := #[]
  /-- What the patterns have matched so far. -/
  matching : Matching := {}
  /-- Instances of a higher generation wait. -/
  generation : Nat := 1
  /-- The place in `Graph.numeric` of the function whose arguments were compared last. -/
  compared : Nat := 0
  /-- Whether a model was examined in this graph, without a result. -/
  examined : Bool := false
  /-- How many models were examined. -/
  models : Nat := 0
  /-- How often the search looked at fractions in the solution of the simplex, less how often it did
  something else. -/
  fractions : Nat := 0
  /-- Whether the next split is for a product, and not for a term that has the wrong value. Neither
  has to end. -/
  forProduct : Bool := true
  /-- How often the search split on each of the sums in `Graph.splits`. -/
  tried : Std.HashMap Nat Nat := {}

abbrev SearchM := ReaderT Context (StateM Search)

@[inline] def level : SearchM Nat := return (← get).levels.size

@[inline] def dom (t : Nat) : SearchM Dom := return (← get).doms.getD t .any

/-! ## Explaining deductions -/

/-- The domain of a term before entry `i`, and the last entry for it before then plus
one. -/
partial def before (s : Search) (t i : Nat) : Dom × Nat :=
  go (s.doms.getD t .any) s.last[t]!
where
  go (d : Dom) (e : Nat) : Dom × Nat :=
    if e > i then
      let entry := s.trail[e - 1]!
      go entry.old entry.previous
    else (d, e)

/-- The entry plus one that established a fact, among those up to `e`, or `0` if it
held from the start. -/
partial def established (s : Search) (fact : Dom) (e : Nat) : Nat :=
  if e == 0 then 0
  else
    let entry := s.trail[e - 1]!
    if entry.old.subset fact then established s fact entry.previous else e

/-! ### Nodes with Booleans alone

These are most of the nodes in many problems, so what the rules say about them is computed directly
here. The checker uses the rules. -/

/-- What is known of a Boolean: `1` if it is true, `0` if it is false, and else `2`. -/
@[inline] def truthOf (d : Dom) : UInt8 := match d with
  | .num ⟨some l, some h⟩ _ => if l == h then (if l == 0 then 0 else 1) else 2
  | _ => 2

/-- What a node implies about its arguments and itself, if these are all Booleans. Nothing that is
known already is returned. `r` is what is known of the node. -/
@[specialize] def deduceBooleans (isBool : Nat → Bool) (get : Nat → UInt8) (i : Nat) (n : Node) :
    Option (List (Nat × Bool)) :=
  match n.op, n.args with
  | .not, [a] =>
    let (r, x) := (get i, get a)
    if r == 2 then if x == 2 then some [] else some [(i, x == 0)]
    else if x == 1 - r then some [] else some [(a, r == 0)]
  | .and, [a, b] => some (connect (get i) (get a) (get b) 1 a b)
  | .or, [a, b] => some (connect (get i) (get a) (get b) 0 a b)
  | .eq, [a, b] =>
    if !isBool a then none
    else
      let (r, x, y) := (get i, get a, get b)
      if r == 2 then if x == 2 || y == 2 then some [] else some [(i, x == y)]
      else if x == 2 then if y == 2 then some [] else some [(a, (r == 1) == (y == 1))]
      else if y == 2 || (r == 1) != (x == y) then some [(b, (r == 1) == (x == 1))] else some []
  | .ite, [c, a, b] =>
    if !isBool a then none
    else
      let (r, t, x, y) := (get i, get c, get a, get b)
      let same (z : UInt8) (u : Nat) : List (Nat × Bool) :=
        if r == z then [] else if z == 2 then [(u, r == 1)] else [(i, z == 1)]
      if t == 1 then some (same x a)
      else if t == 0 then some (same y b)
      else if r == 2 then if x == y && x != 2 then some [(i, x == 1)] else some []
      else if x == 1 - r then some [(c, false)]
      else if y == 1 - r then some [(c, true)]
      else some []
  | _, _ => none
where
  /-- For a conjunction, `unit` is `1`, and for a disjunction it is `0`. -/
  @[inline] connect (r x y unit : UInt8) (a b : Nat) : List (Nat × Bool) :=
    let zero := 1 - unit
    if x == zero || y == zero then if r == zero then [] else [(i, zero == 1)]
    else if r == unit then
      if x == unit then if y == unit then [] else [(b, unit == 1)]
      else if y == unit then [(a, unit == 1)] else [(a, unit == 1), (b, unit == 1)]
    else if x == unit then if y == unit then [(i, unit == 1)]
      else if r == zero then [(b, zero == 1)] else []
    else if r == zero && y == unit then [(a, zero == 1)] else []

/-- `explainNode` for nodes with Booleans alone. -/
def explainBooleans (isBool : Nat → Bool) (n : Node) (i t : Nat) (target : Dom) (e : Nat)
    (s : Search) : Option (List (Nat × Dom)) := Id.run do
  unless n.op matches .and | .or | .not | .eq | .ite do return none
  let terms := i :: n.args
  let mut facts : List (Nat × Nat × UInt8) := []
  let mut fixed : List (Nat × UInt8) := []
  for u in terms do
    if facts.any (·.2.1 == u) || fixed.any (·.1 == u) then continue
    let (d, last) := before s u e
    let x := truthOf d
    if x == 2 then continue
    if truthOf (s.root.getD u .any) == x then fixed := (u, x) :: fixed
    else facts := (established s (.bool (x == 1)) last, u, x) :: facts
  let suffice (facts : List (Nat × Nat × UInt8)) : Bool :=
    let get (u : Nat) : UInt8 := match facts.find? (·.2.1 == u) with
      | some (_, _, x) => x
      | none => (fixed.lookup u).getD 2
    match deduceBooleans isBool get i n with
    | some found =>
      found.any (fun (u, b) => get u == (if b then 0 else 1) || u == t && (Dom.bool b).subset target) ||
        (get t != 2 && (Dom.bool (get t == 1)).subset target)
    | none => false
  unless (deduceBooleans isBool (fun _ => 2) i n).isSome && suffice facts do return none
  -- Leave out facts, the latest first.
  let sorted := facts.mergeSort fun a b => a.1 ≥ b.1
  let kept := sorted.foldl (init := sorted) fun kept f =>
    let less := kept.filter (·.2.1 != f.2.1)
    bif suffice less then less else kept
  return some (kept.map fun (_, u, x) => (u, .bool (x == 1)))

/-- Facts that suffice for the rule of node `i` to restrict `t` to `target` before
entry `e`. -/
def explainNode (n : Node) (i t : Nat) (target : Dom) (e : Nat) (s : Search) :
    List (Nat × Dom) := Id.run do
  let terms := (i :: n.args).eraseDups
  let mut facts : List (Nat × Nat × Dom) := []
  for u in terms do
    let (d, last) := before s u e
    for fact in d.facts do
      unless (s.root.getD u .any).subset fact do
        facts := (established s fact last, u, fact) :: facts
  let root := terms.map fun u => (u, s.root.getD u .any)
  let suffice (facts : List (Nat × Dom)) : Bool :=
    let doms := root.map fun (u, d) =>
      (u, facts.foldl (fun d (v, fact) => if v == u then d.meet fact else d) d)
    let get (u : Nat) : Dom := (doms.lookup u).getD .any
    let d := (implied get i n).foldl (fun d (v, fact) => if v == t then d.meet fact else d) (get t)
    d.isEmpty || d.subset target
  -- Leave out facts, the latest first. Among facts of one entry, leave out those that are
  -- not of the kind that is to be explained: bounds for bits, and bits for bounds.
  let bitwise := target.bits != {}
  let early (a b : Nat × Nat × Dom) : Bool :=
    a.1 > b.1 || a.1 == b.1 && (bitwise == (a.2.2.bits == {}) || bitwise != (b.2.2.bits == {}))
  let mut kept : List (Nat × Dom) := []
  let mut rest := needed suffice [] ((facts.mergeSort early).map (·.2)) facts.length
  -- Weaken those that are needed, so that what is learned from them says more.
  while !rest.isEmpty do
    match rest with
    | [] => break
    | l :: ls =>
      kept := (l.1, weaken l.2 fun d => suffice ((l.1, d) :: kept ++ ls)) :: kept
      rest := ls
  return kept
where
  /-- Facts among `l` that suffice together with `others`, none of which can be left
  out. It halves the list, so that leaving out many facts takes few tries. -/
  needed (suffice : List (Nat × Dom) → Bool) (others l : List (Nat × Dom)) :
      Nat → List (Nat × Dom)
    | 0 => l
    | n + 1 =>
      if suffice others then []
      else if l.length ≤ 1 then l
      else
        let (a, b) := l.splitAt (l.length / 2)
        let a := needed suffice (others ++ b) a n
        a ++ needed suffice (others ++ a) b n
  /-- The weakest version of a fact that is still good enough, found by doubling the
  distance and then halving it. -/
  weaken (fact : Dom) (good : Dom → Bool) : Dom := Id.run do
    let try? (n : Int) : Option Dom := (fact.relax n).filter good
    let mut best := fact
    let mut n : Int := 0
    let mut distance : Int := 1
    for _ in [0:64] do
      match try? (n + distance) with
      | some d => best := d; n := n + distance; distance := 2 * distance
      | none => break
    while distance > 1 do
      distance := distance / 2
      if let some d := try? (n + distance) then
        best := d
        n := n + distance
    return best

/-- The facts that links need, from before entry `e`. -/
def linkFacts (p : Problem) (links : List Link) (e : Nat) (s : Search) : List (Nat × Dom) :=
  let value (u : Nat) : List (Nat × Dom) :=
    match (before s u e).1 with
    | .real S => if S.point?.isSome then (Dom.real S).facts.map ((u, ·)) else []
    | .text (.only s) => [(u, .text (.only s))]
    | d => match d.point? with
      | some n => (Dom.num (.point n)).facts.map ((u, ·))
      | none => []
  links.flatMap fun
    | .equation i => [(i, .bool true)]
    | .branch i => value (p.nodes[i]!.args.headD 0)
    | .value a b => value a ++ value b
    | .congruence .. | .swapped .. | .field .. | .argument .. => []

/-- Facts that suffice for links and their goal to restrict `t` to `target` before entry
`e`. -/
def explainEqual (p : Problem) (links : List Link) (goal : Goal) (t : Nat) (target : Dom) (e : Nat)
    (s : Search) : List (Nat × Dom) :=
  linkFacts p links e s ++
  match goal with
  | .equation i => if target.isEmpty then [(i, .bool false)] else []
  | .clash d _ _ => if target.isEmpty then [(d, .bool true)] else []
  | .apart i d _ _ => (d, .bool true) :: if target.isEmpty then [(i, .bool true)] else []
  | .cycle _ => []
  | .same a b =>
    let u := if t == a then b else a
    let facts := (before s u e).1.facts.map ((u, ·)) ++ (before s t e).1.facts.map ((t, ·))
    let root := (s.root.getD t .any).meet (s.root.getD u .any)
    let suffice (facts : List (Nat × Dom)) : Bool :=
      let d := facts.foldl (·.meet ·.2) root
      d.isEmpty || d.subset target
    -- Those about `t` come last and are left out first.
    facts.reverse.foldl (init := facts) fun kept l =>
      let less := kept.filter (· != l)
      if suffice less then less else kept

/-- Facts that suffice for a reason to restrict `t` to `target` before entry `e`. -/
def explain (r : Reason) (t : Nat) (target : Dom) (e : Nat) : SearchM (List (Nat × Dom)) := do
  let s ← get
  match r with
  | .node i =>
    let ctx ← read
    let n := ctx.graph.nodes[i]!
    match explainBooleans (ctx.sorts.getD · none == some .bool) n i t target e s with
    | some facts => return facts
    | none => return explainNode n i t target e s
  | .cover j =>
    -- The first member is the one that was implied.
    return s.covers[j]!.toList.tail.map fun (u, d) => (u, (before s u e).1.complement d)
  | .linear _ | .real _ | .product _ => return [] -- only used for conflicts
  | .equal links goal => return explainEqual (← read).problem links goal t target e s

/-! ## Shrinking domains -/

/-- A term that keeps changing between two splits is no longer followed after this
many changes, so that `x < y ∧ y < x` does not run forever. It is followed once more before
the next split. For numbers, the simplex finds what many small steps would, so there are few.
That a bit becomes known does not count: there are only so many. -/
def maxChanges : Option Srt → Nat
  | some (.word _) => 8
  | some .int | some .real => 2
  | _ => 30

/-- Look at everything that depends on a term's domain. -/
def notify (ctx : Context) (s : Search) (t : Nat) : Search := Id.run do
  let mut s := { s with terms := s.terms.push t }
  -- Whether a node with Booleans alone implies nothing new. It is looked at when more is known.
  let nothing (s : Search) (n : Node) (u : Nat) : Bool :=
    match deduceBooleans (ctx.sorts.getD · none == some .bool) (truthOf <| s.doms.getD · .any) u n with
    | some [] => true
    | _ => false
  let n := ctx.graph.nodes[t]!
  unless s.waiting[t]! || quiet n.op ctx.sorts[t]! || nothing s n t do
    s := { s with nodes := s.nodes.push t, waiting := s.waiting.set! t true }
  for u in ctx.users[t]! do
    unless s.waiting[u]! || nothing s ctx.graph.nodes[u]! u do
      s := { s with nodes := s.nodes.push u, waiting := s.waiting.set! u true }
  return s

/-- The reason for what follows from equal terms. -/
def reasonFor (goal : Goal) : SearchM Reason := do
  let ctx ← read
  let args (i : Nat) : List Nat := ctx.graph.nodes[i]!.args
  let pairs := match goal with
    | .same a b => [(a, b)]
    | .equation e => (args e).zip (args e).tail
    | .clash d i j => [((args d)[i]!, (args d)[j]!)]
    | .apart e d i j => (args e).zip [(args d)[i]!, (args d)[j]!]
    | .cycle terms =>
      let next := terms.tail ++ terms.take 1
      terms.zipWith (fun (k, j) (l, _) => ((args k)[j]!, l)) next
  return .equal ((← get).classes.explain ctx.graph pairs) goal

/-- The lowest level at which what a reason needs holds, or a higher one. It restricts the term
`t`. -/
def basisOf (ctx : Context) (s : Search) (t : Nat) (reason : Reason) : Nat :=
  let last (n u : Nat) : Nat := match s.last[u]! with
    | 0 => n
    | e + 1 => max n s.trail[e]!.basis
  let start := last 0 t
  match reason with
  | .cover j => s.covers[j]!.foldl (init := start) (start := 1) fun n l => last n l.1
  | .node i => ctx.graph.nodes[i]!.args.foldl last (last start i)
  | .linear _ | .real _ | .product _ => s.levels.size
  | .equal links goal =>
    let start := match goal with
      | .same a b => last (last start a) b
      | .equation e => last start e
      | .clash d _ _ => last start d
      | .apart e d _ _ => last (last start e) d
      | .cycle _ => start
    links.foldl (init := start) fun n => fun
      | .equation e => last n e
      | .branch i => last n (ctx.graph.nodes[i]!.args.headD 0)
      | .value a b => last (last n a) b
      | .congruence .. | .swapped .. | .field .. | .argument .. => n

/-- The most bits in an end of an interval that is not one number. Products of ends would have more
and more: from `x = x * x` and `x ≥ 2` follows `x ≥ 4`, `x ≥ 16`, and so on. -/
def maxEndBits : Nat := 512

/-- The end of a slightly larger interval, with a shorter number. A number that is too large or too
small for that is replaced by a power of two, by `0` or by no end. -/
def further (l : Limit) (upper : Bool) : Option Limit :=
  if max l.value.num.natAbs.log2 l.value.den.log2 ≤ maxEndBits then some l
  -- Look at lower ends only.
  else if upper then (lower (l.scale (-1))).map (·.scale (-1))
  else lower l
where
  lower (l : Limit) : Option Limit :=
    let q := l.value
    let large : Rat := (2 ^ maxEndBits : Nat)
    if large ≤ q then some { value := large }
    else if q ≤ -large then none
    else if 0 < q && q * large ≤ 1 then some ⟨0, true⟩
    else if q < 0 && -1 ≤ q * large then some { value := -1 / large }
    else some { l with value := simplest (q - q.abs / 1099511627776) q }

/-- A domain that is a little larger than `new`, if that has long numbers. -/
def shorten (old new : Dom) : Dom := match new with
  | .real S =>
    let T : Span := ⟨S.lo.bind (further · false), S.hi.bind (further · true)⟩
    if T == S || S.point?.isSome then new else old.meet (.real T)
  | _ => new

/-- Restrict a term to a domain, for a reason or because of equal terms. Returns whether that
changed anything. -/
def assign (t : Nat) (d : Dom) (reason : Option Reason) (goal : Option Goal := none) :
    SearchM Bool := do
  let s ← get
  let old := s.doms.getD t .any
  if old.subset d then return false
  let new := old.meet d
  if new.isEmpty then
    let reason ← match goal with
      | some goal => some <$> reasonFor goal
      | none => pure reason
    let facts ← match reason with
      | some r => explain r t .empty s.trail.size
      | none => pure []
    modify fun s => { s with conflict := some { facts, hint := reason } }
    return true
  let ctx ← read
  let sort := ctx.sorts.getD t none
  let new := if sort == some .int then old.clip ctx.greatest new
    else if sort == some .real then shorten old new else new
  if new == old then return false
  let lvl := s.levels.size
  -- The links are only worked out here if they show that this holds at a lower level.
  let (reason, goal) ← match goal with
    | some g => if s.late then pure (some (← reasonFor g), none) else pure (reason, goal)
    | none => pure (reason, none)
  let basis := match reason with
    | some r => if s.late then basisOf ctx s t r else lvl
    | none => lvl
  modify fun s => Id.run do
    let previous := s.last[t]!
    let mut s := { s with
      trail := s.trail.push { term := t, old, previous, reason, goal, level := lvl, basis }
      last := s.last.set! t (s.trail.size + 1)
      doms := s.doms.set! t new }
    if lvl == 0 then s := { s with root := s.root.set! t new }
    return s
  modify fun s => Id.run do
    let n := s.changes[t]!
    let mut s := s
    if new.bits == old.bits then
      s := { s with changes := s.changes.set! t (n + 1) }
      if n == 0 then s := { s with changed := s.changed.push t }
    if n > maxChanges sort then return s
    return notify ctx s t
  return true

/-- Record a deduction at level `0`, where the checker has to follow. -/
def record (r : Reason) : SearchM Unit := do
  if (← level) == 0 then modify fun s => { s with steps := s.steps.push (.shrink r) }

def visitNode (i : Nat) : SearchM Unit := do
  modify fun s => { s with waiting := s.waiting.set! i false, work := s.work + 1 }
  let ctx ← read
  let n := ctx.graph.nodes[i]!
  let facts : List (Nat × Dom) :=
    let doms := (← get).doms
    match deduceBooleans (ctx.sorts.getD · none == some .bool) (truthOf <| doms.getD · .any) i n with
    | some facts => facts.map fun (t, b) => (t, Dom.bool b)
    | none => implied (doms.getD · .any) i n
  let mut changed := false
  for (t, d) in facts do
    if (← get).conflict.isNone then
      if ← assign t d (some (.node i)) then changed := true
  if changed then record (.node i)

/-- Look at a cover when a term's domain shrinks. Returns whether to keep watching
the term. The first two members of a cover are watched. -/
def visitCover (j t : Nat) : SearchM Bool := do
  let c := (← get).covers[j]!
  if c.size < 2 then return false
  let doms := (← get).doms
  let excluded (l : Nat × Dom) : Bool := (doms.getD l.1 .any).disjoint l.2
  -- Put the excluded member that brought us here second.
  let (c, moved) :=
    if c[1]!.1 == t && excluded c[1]! then (c, false)
    else if c[0]!.1 == t && excluded c[0]! then (c.swapIfInBounds 0 1, true)
    else (#[], false)
  if c.isEmpty then return true
  let first := c[0]!
  if (doms.getD first.1 .any).subset first.2 then
    if moved then modify fun s => { s with covers := s.covers.set! j c }
    return true
  let mut other := 0
  for k in [2:c.size] do
    if !excluded c[k]! then
      other := k
      break
  if other != 0 then
    let u := c[other]!.1
    modify fun s => { s with
      covers := s.covers.set! j (c.swapIfInBounds 1 other)
      watches := s.watches.modify u (·.push (j, c[other]!.2)) }
    return false
  if moved then modify fun s => { s with covers := s.covers.set! j c }
  if excluded first then
    modify fun s => { s with conflict := some {
      facts := c.toList.map fun (t, d) => (t, (doms.getD t .any).complement d)
      hint := some (.cover j) } }
    if (← level) == 0 then record (.cover j)
  else if ← assign first.1 first.2 (some (.cover j)) then record (.cover j)
  return true

/-- Look at a cover with fewer than two members. -/
def visitUnit (j : Nat) : SearchM Unit := do
  let s ← get
  let c := s.covers[j]!.toList
  if c.all fun (t, d) => s.doms[t]!.disjoint d then
    modify fun s => { s with conflict := some {
      facts := c.map fun (t, d) => (t, s.doms[t]!.complement d), hint := some (.cover j) } }
    if s.levels.isEmpty then record (.cover j)
  else for (t, d) in c do
    if ← assign t d (some (.cover j)) then record (.cover j)

def visitCovers (t : Nat) : SearchM Unit := do
  let watching := (← get).watches[t]!
  modify fun s => { s with watches := s.watches.set! t #[], work := s.work + watching.size }
  let mut kept := #[]
  for (j, d) in watching do
    if (← get).conflict.isSome || !(← dom t).disjoint d then kept := kept.push (j, d)
    else if ← visitCover j t then kept := kept.push (j, d)
  modify fun s => { s with watches := s.watches.modify t (kept ++ ·) }

/-- Apply every rule and cover until nothing changes or there is a conflict. -/
partial def propagate : SearchM Unit := do
  let s ← get
  if s.conflict.isSome then
    modify fun s => { s with
      waiting := s.nodes.foldl (·.set! · false) s.waiting
      nodes := #[], terms := #[], units := #[] }
  else if let some j := s.units.back? then
    modify fun s => { s with units := s.units.pop }
    visitUnit j
    propagate
  else if let some t := s.terms.back? then
    modify fun s => { s with terms := s.terms.pop }
    visitCovers t
    propagate
  else if let some i := s.nodes.back? then
    modify fun s => { s with nodes := s.nodes.pop }
    visitNode i
    propagate

/-- Look for terms that are equal because of what has changed. Returns whether that
restricted a domain. -/
def checkClasses : SearchM Bool := do
  let ctx ← read
  let found ← modifyGet fun s =>
    -- Take the classes out of the state, so that they are updated in place.
    let classes := s.classes
    let s := { s with classes := default }
    let changed := (s.trail.extract classes.seen s.trail.size).map (·.term)
    let before := classes.work
    let classes := classes.update ctx.graph ctx.equations s.doms s.trail.size changed
    (classes.found, { s with
      work := s.work + (classes.work - before), classes := { classes with found := #[] } })
  let mut restricted := false
  for (goal, t) in found do
    let s ← get
    if s.conflict.isSome then break
    let d := match goal with
      | .same a b => s.doms[if t == a then b else a]!
      | .equation _ => .bool true
      | .clash .. | .apart .. => .bool false
      | .cycle _ => .empty
    let old := s.doms[t]!
    if old.meet d == old then continue
    if s.levels.isEmpty then
      let reason ← reasonFor goal
      if ← assign t d (some reason) then
        record reason
        restricted := true
    else if ← assign t d none goal then restricted := true
  return restricted

/-- Terms that would contain themselves: each is built by a constructor, and its argument with the
index that is given is in the class of the next one. -/
def circle (ctx : Context) (s : Search) : List (Nat × Nat) := Id.run do
  let g := ctx.graph
  let c := s.classes
  -- The classes that are done, and those that contain the one that is looked at.
  let mut done : Std.HashSet Nat := {}
  let mut above : Std.HashSet Nat := {}
  for (start, _) in g.uses.datatypes do
    let r := c.root[start]!
    if done.contains r then continue
    let some k := c.built[r]! | continue
    -- Terms with the index of the argument that comes next, and their classes.
    let mut stack := [(k, 0, r)]
    above := above.insert r
    while !stack.isEmpty do
      let (k, j, r) := stack.headD default
      stack := stack.tail
      let some a := g.nodes[k]!.args[j]? |
        done := done.insert r
        above := above.erase r
        continue
      let q := c.root[a]!
      stack := (k, j + 1, r) :: stack
      if above.contains q then
        let inner := stack.takeWhile (·.2.2 != q) ++ (stack.find? (·.2.2 == q)).toList
        return inner.reverse.map fun (k, j, _) => (k, j - 1)
      if done.contains q then continue
      if let some l := c.built[q]! then
        above := above.insert q
        stack := (l, 0, q) :: stack
  return []

/-- Look for terms that would contain themselves. -/
def checkCircles : SearchM Unit := do
  let ctx ← read
  let terms := ctx.graph.uses.datatypes
  if terms.isEmpty then return
  let found := circle ctx (← get)
  modify fun s => { s with work := s.work + terms.size }
  if let (k, _) :: _ := found then
    let reason ← reasonFor (.cycle found)
    if ← assign k .empty (some reason) then record reason

/-- Apply every rule and cover, and look for equal terms, until nothing changes or there is a
conflict. What is known of terms that are new comes first, so that no rule has to guess it. -/
partial def saturate : SearchM Unit := do
  if !(← get).classes.pending.isEmpty && (← get).conflict.isNone then let _ ← checkClasses
  propagate
  if (← read).equations.enabled && (← get).conflict.isNone then
    if ← checkClasses then saturate

/-! ## Learning -/

def bumpTerm (t : Nat) : SearchM Unit :=
  modify fun s => { s with heap := s.heap.bump t s.bump }

/-- Look at what was added, in the current cell. -/
def Search.look (ctx : Context) (s : Search) (b : Batch) : Search := Id.run do
  let mut s := s
  for i in b.nodes do
    unless s.waiting[i]! do
      s := { s with nodes := s.nodes.push i, waiting := s.waiting.set! i true }
  let mut seen : Std.HashSet Nat := {}
  for j in b.covers do
    let c := s.covers[j]!
    if c.size < 2 then s := { s with units := s.units.push j }
    else
      for t in [c[0]!.1, c[1]!.1] do
        unless seen.contains t do
          seen := seen.insert t
          s := { s with terms := s.terms.push t }
  -- Take these out of the state, so that they are updated in place.
  let (bounds, classes) := (s.bounds, s.classes)
  s := { s with bounds := {}, classes := {} }
  return { s with
    bounds := b.bounds.foldl (·.visit ctx.arithmetic s.doms · s.trail.size) bounds
    classes := { classes with pending := classes.pending ++ b.terms } }

/-- Undo everything above a level. -/
def backtrack (target : Nat) : SearchM Unit := do
  if (← level) ≤ target then return
  let ctx ← read
  modify fun s => Id.run do
    let start := s.levels[target]!
    -- Take the arrays out of the state, so that they are updated in place.
    let mut (doms, trail, last) := (s.doms, s.trail, s.last)
    let mut s := { s with doms := #[], trail := #[], last := #[], followed := false, late := true }
    while trail.size > start do
      let entry := trail.back!
      let t := entry.term
      if ctx.sorts.getD t none == some .bool then
        s := { s with phase := s.phase.set! t ((doms.getD t .any).itv.isTrue) }
        if !ctx.justify && t < ctx.added then s := { s with heap := s.heap.insert t }
      trail := trail.pop
      doms := doms.set! t entry.old
      last := last.set! t entry.previous
    while s.unsettled.back?.any (·.1 > start) do
      s := { s with settled := s.unsettled.back!.2, unsettled := s.unsettled.pop }
    while s.marks.back?.any (·.1 > start) do
      let t := s.marks.back!.2
      s := { s with
        relevant := s.relevant.set! t false, marks := s.marks.pop
        byHead := s.byHead.modify ctx.graph.head[t]! (·.pop) }
    let (bounds, classes) := (s.bounds, s.classes)
    s := { s with bounds := {}, classes := {} }
    s := { s with
      doms, trail, last
      levels := s.levels.take target, bounds := bounds.backtrack start
      classes := { classes.backtrack start with pending := #[] } }
    -- What was added and looked at above the level has to be looked at again.
    if s.batches.back?.all (·.level ≤ target) then return s
    let mut again : Batch := { level := target }
    while s.batches.back?.any (·.level > target) do
      again := again.append s.batches.back!
      s := { s with batches := s.batches.pop }
    -- A cover is watched from here on if neither of the members that it is watched by is excluded.
    again := { again with covers := again.covers.filter fun j =>
      let c := s.covers[j]!
      let excluded (l : Nat × Dom) : Bool := s.doms[l.1]!.disjoint l.2
      c.size < 2 || excluded c[0]! || excluded c[1]! }
    s := s.look ctx again
    return if target == 0 then s else { s with batches := s.batches.push again }

/-- Add a cover to the search and to the steps. -/
def addCover (c : List (Nat × Dom)) (hints : List Reason) : SearchM Nat := do
  let j := (← get).covers.size
  modify fun s => { s with
    covers := s.covers.push c.toArray, steps := s.steps.push (.learn c hints) }
  if let (t, d) :: (u, e) :: _ := c then
    modify fun s => { s with
      watches := (s.watches.modify t (·.push (j, d))).modify u (·.push (j, e)) }
  return j

/-- Add an axiom to the search and to the steps. It has to be looked at (`Search.look`). -/
def Search.addAxiom (s : Search) (c : Cover) (a : Axiom) : Search :=
  let j := s.covers.size
  let s := { s with covers := s.covers.push c.toArray, steps := s.steps.push (.assume c a) }
  match c with
  | (t, d) :: (u, e) :: _ =>
    { s with watches := (s.watches.modify t (·.push (j, d))).modify u (·.push (j, e)) }
  | _ => s

/-- How many levels to undo at most, beyond the one that a conflict depends on, to get to the lowest
one where the learned cover implies something. That is often much lower. But most of what is between
them is about other parts of the problem, and would have to be found again. -/
def maxJump : Nat := 3

/-- A fact that a conflict needs, with the entry that established it. -/
structure Needed where
  place : Nat
  entry : Entry
  fact : Dom

/-- What is known about whether facts follow from earlier ones that a conflict needs. -/
structure Shorten where
  /-- Facts that follow, by the place of the entry that established them, with the reasons. -/
  holds : Std.HashMap Nat (Dom × Reason) := {}
  /-- Facts that do not, or for which it took too long. -/
  fails : Std.HashMap Nat Dom := {}
  /-- How many more reasons can be looked at. -/
  left : Nat

/-- The most reasons to look at to leave out facts of one learned cover. -/
def maxReasons : Nat := 200

/-- Whether a fact follows from those in `facts` that were established before it, which are given by
term. It cannot if something it depends on has a basis that none of them has. -/
partial def follows (facts : Std.HashMap Nat (List Needed)) (bases : Std.HashSet Nat) (f : Needed) :
    StateT Shorten SearchM Bool := do
  let known ← get
  if known.holds[f.place]?.any (·.1.subset f.fact) then return true
  if known.fails[f.place]?.any (f.fact.subset ·) then return false
  let fail : StateT Shorten SearchM Bool := do
    modify fun k => { k with fails := k.fails.insert f.place f.fact }
    return false
  if known.left == 0 then return ← fail
  let reason ← match f.entry.goal with
    | some goal => some <$> reasonFor goal
    | none => pure f.entry.reason
  let some reason := reason | return ← fail
  modify fun k => { k with left := k.left - 1 }
  let s ← getThe Search
  let mut open_ : List Needed := []
  for (t, d) in ← explain reason f.entry.term f.fact f.place do
    for fact in d.facts do
      let place := established s fact (before s t f.place).2
      if place == 0 then continue
      let entry := s.trail[place - 1]!
      if entry.level == 0 then continue
      if (facts.getD t []).any fun g => g.place < f.place && g.fact.subset fact then continue
      if !bases.contains entry.basis then return ← fail
      open_ := { place := place - 1, entry, fact } :: open_
  for g in open_ do
    unless ← follows facts bases g do return ← fail
  modify fun k => { k with holds := k.holds.insert f.place (f.fact, reason) }
  return true

/-- Learn from a conflict, and undo at least the level that it depends on. Returns whether the
problem is refuted. -/
def learn (conflict : Conflict) : SearchM Bool := do
  modify fun s => { s with
    conflict := none, conflicts := s.conflicts + 1
    needed := s.needed ++ Array.replicate (s.trail.size - s.needed.size) .any }
  let size := (← get).trail.size
  -- Mark the entries that established a domain as needed. Those that were not marked before are
  -- added to a set that is ordered by their basis, and then by their place.
  let need (left : Std.TreeSet Nat) (t : Nat) (d : Dom) (e : Nat) : SearchM (Std.TreeSet Nat) := do
    let mut left := left
    for fact in d.facts do
      let s ← get
      let i := established s fact (before s t e).2
      if i == 0 then continue
      let entry := s.trail[i - 1]!
      if entry.level == 0 then continue
      if s.needed[i - 1]! == .any then left := left.insert (entry.basis * size + (i - 1))
      modify fun s => { s with needed := s.needed.modify (i - 1) (·.meet fact) }
      bumpTerm t
    return left
  let mut left : Std.TreeSet Nat := {}
  for (t, d) in conflict.facts do left ← need left t d size
  -- Replace the latest needed fact by its explanation, until only one is left with its basis. The
  -- others have a lower one. Those that hold at level `0` are explained too.
  let mut hints : List (Nat × Reason) := []
  let mut unique : Option (Entry × Dom) := none
  let mut others : Array Needed := #[]
  while !left.isEmpty do
    let key := left.maxD 0
    left := left.erase key
    let i := key % size
    let s ← get
    let fact := s.needed[i]!
    let entry := s.trail[i]!
    modify fun s => { s with needed := s.needed.set! i .any }
    let settled := entry.basis > 0 && (unique.isSome ||
      fact.hasOpposite && left.max?.all (· / size < entry.basis))
    let reason ← if settled then pure none else match entry.goal with
      | some goal => some <$> reasonFor goal
      | none => pure entry.reason
    match reason with
    | some r =>
      hints := (i, r) :: hints
      for (t, d) in ← explain r entry.term fact i do left ← need left t d i
    | none =>
      if unique.isNone then unique := some (entry, fact)
      others := others.push { place := i, entry, fact }
  -- The first one is `unique`. Leave out others that follow from the rest.
  if others.size > 2 then
    let facts := others.foldl (init := ({} : Std.HashMap Nat (List Needed))) fun m f =>
      m.insert f.entry.term (f :: m.getD f.entry.term [])
    let bases := others.foldl (·.insert ·.entry.basis) ({} : Std.HashSet Nat)
    let first := (others.map (·.place))[0]?.getD 0
    let (kept, known) ← (others.filterM fun (f : Needed) => do
      if f.place == first || f.entry.reason.isNone && f.entry.goal.isNone then return true
      return !(← follows facts bases f)).run { left := maxReasons }
    others := kept
    hints := known.holds.fold (init := hints) fun hints i (_, r) => (i, r) :: hints
  let mut implied := 0
  let mut excluded : List (Nat × Dom) := []
  for f in others.toList.tail do
    implied := max implied f.entry.basis
    let parts := if f.fact.hasOpposite then [f.fact] else f.fact.facts
    excluded := excluded ++ parts.map (f.entry.term, ·)
  let reasons := (hints.mergeSort fun a b => a.1 ≤ b.1).map (·.2) ++ conflict.hint.toList
  modify fun s => { s with bump := s.bump * 1.05 }
  if (← get).bump > 1e100 then
    modify fun s => { s with bump := s.bump * 1e-100, heap := s.heap.rescale 1e-100 }
  match unique with
  | none =>
    -- The facts hold at level 0.
    let j ← addCover [] reasons
    modify fun s => { s with steps := s.steps.push (.shrink (.cover j)) }
    return true
  | some (entry, fact) =>
    let root := (← get).root
    let negate (t : Nat) (fact : Dom) : Nat × Dom := (t, (root.getD t .any).complement fact)
    let c := negate entry.term fact :: excluded.map fun (t, fact) => negate t fact
    let target := if implied + maxJump < entry.basis then entry.basis - 1
      else min implied (entry.basis - 1)
    backtrack target
    let j ← addCover c reasons
    -- It may imply the same at lower levels, so it is looked at again there.
    let ctx ← read
    let batch := { level := target, covers := #[j] }
    modify fun s =>
      let s := s.look ctx batch
      if target == 0 then s else { s with batches := s.batches.push batch }
    return false

/-! ## Splitting -/

/-- Look again at the terms that were no longer followed. Returns whether there were any. It does
so only once in a cell, because bounds can change without end. -/
def follow : SearchM Bool := do
  if (← get).followed then return false
  let ctx ← read
  modifyGet fun s => Id.run do
    let mut s := s
    let mut found := false
    for u in s.changed do
      if s.changes[u]! > maxChanges (ctx.sorts.getD u none) + 1 then
        s := notify ctx s u
        found := true
      s := { s with changes := s.changes.set! u 0 }
    return (found, { s with changed := #[], followed := true })

/-- Look at the covers of the terms that are still not followed. Rules can change a bound without end, but
covers cannot, since there are only so many. Returns whether something follows. -/
def followCovers : SearchM Bool := do
  let ctx ← read
  let s ← get
  let size := s.trail.size
  for u in s.changed do
    if s.changes[u]! > maxChanges (ctx.sorts.getD u none) then visitCovers u
  let s ← get
  return s.conflict.isSome || s.trail.size != size

/-- How often to look at fractions before something else is tried. -/
def maxFractions : Nat := 20

/-- Split a cell: assume a fact, and return to its opposite if that is refuted. -/
def guess (t : Nat) (d : Dom) : SearchM Unit := do
  let ctx ← read
  let old := (← get).doms.getD t .any
  if (old.meet d).isEmpty then
    -- That refutes nothing. The bits and the bounds of a term that is no longer followed can
    -- contradict each other, so look at it again.
    modify fun s => notify ctx { s with work := s.work + 1 } t
  else
    modify fun s => { s with levels := s.levels.push s.trail.size, followed := false, late := false }
    let _ ← assign t d none

/-- Split on a sum, or on another term, and count that. -/
def trySum (t : Nat) (d : Dom) : SearchM Unit := do
  modify fun s => { s with tried := s.tried.alter t fun n => some (n.getD 0 + 1) }
  guess t d

/-- The Boolean term with the highest score that has no value yet. -/
partial def nextBoolean : SearchM (Option Nat) := do
  let next ← modifyGet fun s =>
    -- Take the heap out of the state, so that it is updated in place.
    let heap := s.heap
    let s := { s with heap := { score := .empty, place := #[] } }
    match heap.pop with
    | (none, heap) => (none, { s with heap })
    | (some t, heap) => (some (t, (s.doms.getD t .any).point?.isSome), { s with heap })
  match next with
  | none => return none
  | some (t, known) => if known then nextBoolean else return some t

/-- Find out why a term has its value, and mark every term that this depends on. Returns a
Boolean that has to have a value first, and the value to try. -/
partial def justify (i : Nat) : SearchM (Option (Nat × Bool)) := do
  let s ← get
  if s.relevant[i]! then return none
  let ctx ← read
  let n := ctx.graph.nodes[i]!
  let value (t : Nat) : Option Bool := s.doms[t]!.point?.map (· != 0)
  let now := value i
  if ctx.sorts[i]! == some .bool && now.isNone then return some (i, s.phase[i]!)
  -- One of two arguments that has the value `b`.
  let either (a c : Nat) (b : Bool) : List Nat ⊕ Nat :=
    if value a == some b then .inl [if value c == some b && s.relevant[c]! then c else a]
    else if value c == some b then .inl [c]
    else if value a == some !b then .inr c
    else if value c == some !b || s.heap.score.get! c ≤ s.heap.score.get! a then .inr a
    else .inr c
  -- A term of a finite sort has one of the values.
  if let some equations := ctx.graph.choices[i]? then
    if !equations.any (value · == some true) then
      if let some e := equations.find? (value · == none) then return some (e, true)
  let next : List Nat ⊕ Nat × Bool := match n.op, n.args, now with
    | .and, [a, c], some false => (either a c false).map id (·, false)
    | .or, [a, c], some true => (either a c true).map id (·, true)
    | .ite, [c, a, b], _ => match value c with
      | some v => .inl [c, if v then a else b]
      | none => .inr (c, s.phase[c]!)
    | .forall .., _, some v =>
      .inl ((ctx.graph.instances.getD i #[]).toList.filterMap fun m =>
        if m.witness != v then some m.result else none)
    | .apply .., args, _ | .read, args, _ => .inl (args ++ ctx.graph.tests.getD i [])
    | .witness .., _, _ => .inl []
    | _, args, _ => .inl args
  match next with
  | .inr split => return some split
  | .inl terms =>
    for t in terms do
      if let some split ← justify t then return some split
    modify fun s => { s with
      relevant := s.relevant.set! i true, marks := s.marks.push (s.trail.size, i)
      byHead := s.byHead.modify ctx.graph.head[i]! (·.push i) }
    return none

/-- A Boolean to split on, and the value to try first. At level `0`, this looks at all assertions,
since what is marked there never has to be marked again. -/
def nextSplit : SearchM (Option (Nat × Bool)) := do
  if (← read).justify then
    modify fun s => { s with work := s.work + 1 }
    let asserts := (← read).problem.asserts
    let settle (new : Nat × Nat) : SearchM Unit := modify fun s =>
      if new == s.settled then s
      else { s with settled := new, unsettled := s.unsettled.push (s.trail.size, s.settled) }
    let (k, n) := (← get).settled
    let mut first := none
    for i in [k:asserts.size] do
      if let some split ← justify asserts[i]! then
        if first.isNone then first := some (i, split)
        if (← level) != 0 then break
    if let some (i, split) := first then
      settle (i, n)
      return some split
    -- What was added later also matters if the other node does.
    for i in [n:(← get).added.size] do
      let s ← get
      let w := s.added[i]!
      let asked := (← read).graph.shared.contains w.because
      if (s.relevant[w.because]! || asked) && w.exception.all (· != s.doms[w.because]!.itv.isTrue) then
        if let some split ← justify w.node then
          settle (asserts.size, i)
          return some split
    settle (asserts.size, (← get).added.size)
    return none
  else
    let next ← nextBoolean
    let phase := (← get).phase
    return next.map fun t => (t, phase[t]!)

/-- The number in an interval that is closest to `n`. -/
def closest (n : Int) (I : Itv) : Int :=
  let n := match I.lo with
    | some l => max l n
    | none => n
  match I.hi with
  | some h => min h n
  | none => n

/-- The value for a term that the simplex suggests, or else `0`. -/
def suggestion (a : Arithmetic) (s : Search) (t : Nat) : Rat :=
  match a.varOf[t]? with
  | some v => s.bounds.simplex.valueAt v
  | none => 0

/-- A number for a bit-vector that is in its domain, and close to `start` if possible. -/
def wordFrom (w : Nat) (d : Dom) (start : Int) : BitVec w :=
  let lo := (d.itv.lo.getD 0).toNat
  let v := (d.bits.leastFrom w (max lo start.toNat)).filter fun (n : Nat) => d.has n
  .ofNat w ((v <|> d.bits.leastFrom w lo).getD 0)

/-- A model whose constants have values from the cell: those closest to what the simplex
suggests if `suggest`, and else those closest to `0`. Constants of a sort that the
search does not know keep their default. -/
def candidate (p : Problem) (a : Arithmetic) (s : Search) (suggest : Bool) : Model :=
  let start (i : Nat) : Int := if suggest then (suggestion a s i).floor else 0
  Nat.fold p.nodes.size (init := {}) fun i _ m =>
    match p.nodes[i].op with
    | .const x .bool => m.set x (.bool (s.doms.getD i .any).itv.isTrue)
    | .const x .int => m.set x (.int (closest (start i) (s.doms.getD i .any).itv))
    | .const x .real => m.set x (.real ((s.doms.getD i .any).span.closest (suggestion a s i)))
    | .const x (.word w) => m.set x (.word w (wordFrom w (s.doms.getD i .any) (start i)))
    | _ => m

/-- The value of an expression in the solution of the simplex, if it has one. -/
def solutionOf (ctx : Context) (s : Search) (x : Linear) : Option Rat :=
  if x.terms.all fun (t, _) => ctx.arithmetic.varOf.contains t then
    some (s.bounds.valueOf ctx.arithmetic x)
  else none

/-- The same for a term that is a number. -/
def numberIn (ctx : Context) (s : Search) (t : Nat) : Option Rat :=
  if ctx.sorts[t]! == some .real then
    let x := ctx.graph.flatten ctx.graph.quotients[t]!
    (solutionOf ctx s x.sum).map (· / x.den)
  else solutionOf ctx s ctx.linears[t]!

/-- What the cell says about the values of terms, when there are functions. -/
def sketch (ctx : Context) (s : Search) : Sketch where
  graph := ctx.graph
  doms := s.doms
  root := s.classes.root
  terms := s.classes.terms
  built := s.classes.built
  phase := (s.phase[·]!)
  number t d :=
    let start := ((solutionOf ctx s ctx.linears[t]!).getD 0).floor
    match ctx.sorts[t]! with
    | some (.word w) => (wordFrom w d start).toNat
    | _ => closest start d.itv
  real t d := d.span.closest ((numberIn ctx s t).getD 0)
  matters := if ctx.justify then (s.relevant[·]!) else fun _ => true
  usual := ctx.justify

/-- What the cell says about strings. -/
def textView (ctx : Context) (s : Search) : TextView :=
  let value (x : Linear) : Int := x.terms.foldl (init := x.const) fun n (t, k) =>
    n + k * closest ((solutionOf ctx s (.term t)).getD 0).floor s.doms[t]!.itv
  { graph := ctx.graph, doms := s.doms, classes := s.classes, value
    matters := fun i =>
      !ctx.justify || s.relevant[i]! || ctx.graph.shared.contains i || ctx.graph.defined.contains i
    codes := ctx.graph.ground.filterMap fun i => match ctx.graph.nodes[i]! with
      | ⟨.text .toCode, [t]⟩ => if 0 ≤ value (.term i) then some (i, t) else none
      | _ => none }

/-- The most pivots for one cell. -/
def maxPivots : Nat := 2000

/-- Look for a contradiction between the inequalities that the cell implies. -/
def checkLinear : SearchM Unit := do
  let { arithmetic := a, graph, .. } ← read
  modify fun s =>
    -- Take the bounds out of the state, so that they are updated in place.
    let bounds := s.bounds
    let s := { s with bounds := default }
    let before := bounds.simplex.work
    let size := s.trail.size
    let seen := bounds.seen
    let bounds := (size - seen).fold (init := bounds) fun i _ bounds =>
      let t := s.trail[seen + i]!.term
      let bounds := a.users[t]!.foldl (·.visit a s.doms · (seen + i + 1)) bounds
      (bounds.cutsOf.getD t #[]).foldl (·.visit a s.doms · (seen + i + 1)) bounds
    let bounds := { bounds with seen := size }
    -- Without sums and products, the domains say everything.
    if bounds.rows.isEmpty && a.powers.isEmpty && a.absurd.isEmpty then { s with bounds } else
    let absurd := a.absurd.find? fun (_, condition) =>
      condition.all fun (c, b) => s.doms[c]!.itv == .point (if b then 1 else 0)
    let (refutation, bounds) : Option Refutation × Bounds := match absurd with
      | some (source, condition) =>
        let facts := condition.toList.map fun (c, b) => (c, Dom.bool b)
        (some { facts, reason := .product [(1, source)] }, bounds)
      | none => bounds.check a graph s.doms maxPivots
    { s with
      work := s.work + (bounds.simplex.work - before), bounds
      conflict := refutation.map fun r => { facts := r.facts, hint := some r.reason } }

/-- Give all variables of the simplex values that are numbers, if there are strict bounds. -/
def settle : SearchM Unit := modify fun s =>
  if s.bounds.simplex.strict then
    let bounds := s.bounds
    let s := { s with bounds := default }
    { s with bounds := { bounds with simplex := bounds.simplex.settle } }
  else s

/-- The most times that a cell is cut. -/
def maxCutRounds : Nat := 20

/-- Add inequalities for terms that are equal because of functions, but not in the solution
of the simplex. Each term is compared with its neighbor in the forest, so that the
explanations are short. Returns whether there were any, or a conflict if two such terms are
never equal. -/
def cutClasses (ctx : Context) (s : Search) (before bounds : Bounds) :
    Except Conflict (Bool × Bounds) := do
  let mut bounds := bounds
  let mut found := false
  for t in ctx.equations.numbers do
    let some (u, _) := s.classes.edge[t]! | continue
    if ctx.sorts[t]! == some .real then
      let (x, y) := (ctx.graph.quotients[u]!, ctx.graph.quotients[t]!)
      let value (x : Quotient) : Rat := before.realValueOf ctx.arithmetic (ctx.graph.flatten x)
      let (v, w) := (value x, value y)
      if v == w then continue
      let links := s.classes.explain ctx.graph [(t, u)]
      let (source, e) : RealSource × Positive :=
        if v < w then (.equal links t u, .between y x) else (.equal links u t, .between x y)
      let sum := (e.round ctx.sorts).sum
      let e := ctx.graph.flattenSum sum
      let facts := linkFacts ctx.problem links s.trail.size s
      if e.terms.isEmpty then
        let weights := [(1, source)]
        throw { facts, hint := some (if sum.terms.isEmpty then .real weights else .product weights) }
      let (new, bounds') := bounds.addCut ctx.arithmetic before source facts e s.trail.size
      bounds := bounds'
      found := found || new
      continue
    let (x, y) := (ctx.linears[u]!, ctx.linears[t]!)
    let (v, w) := (before.valueOf ctx.arithmetic x, before.valueOf ctx.arithmetic y)
    if v == w then continue
    let value := v - w
    let e := x.sub y
    let links := s.classes.explain ctx.graph [(t, u)]
    let (source, e) : Source × Linear := if value < 0 then (.equal links t u, e)
      else (.equal links u t, e.scale (-1))
    let facts := linkFacts ctx.problem links s.trail.size s
    if e.terms.isEmpty then throw { facts, hint := some (.linear [(1, source)]) }
    let (new, bounds') := bounds.addCut ctx.arithmetic before (.integer source) facts e s.trail.size
    bounds := bounds'
    found := found || new
  return (found, bounds)

/-- The most pivots for each step on the way to a solution in which products of real terms are right. -/
def maxDivePivots : Nat := 200

/-- Look for a solution of the simplex in which all products of real terms are right, if there are any
that are wrong. Returns whether that worked. -/
def diveIn : SearchM Bool := do
  let ctx ← read
  let a := ctx.arithmetic
  if a.powers.isEmpty then return false
  modifyGet fun s =>
    let bounds := s.bounds
    let s := { s with bounds := default }
    if (bounds.wrongPowers a).isEmpty then (false, { s with bounds })
    else
      let before := bounds.simplex.work
      let (found, bounds) := bounds.dive a maxDivePivots
      if found then (found, { s with work := s.work + (bounds.simplex.work - before), bounds })
      else
        let different := (ctx.comparisons.filter fun (e, _) => s.doms[e]!.itv.isFalse).map (·.1)
        let (point, work) := bounds.sample a ctx.graph s.doms different
        let (found, bounds) := match point with
          | some hints => bounds.dive a maxDivePivots hints
          | none => (false, bounds)
        (found, { s with work := s.work + (bounds.simplex.work - before) + work, bounds })

/-- Add inequalities about products and equal terms until the simplex has a solution that
meets all that the cell implies, or until there is a contradiction. -/
def checkCuts : SearchM Unit := do
  let ctx ← read
  settle
  if ctx.linear && ctx.equations.numbers.isEmpty && ctx.arithmetic.realProducts.isEmpty then return
  if ← diveIn then return
  for _ in [0:maxCutRounds] do
    if (← get).conflict.isSome then return
    let found ← modifyGet fun s =>
      let bounds := s.bounds
      let s := { s with bounds := default }
      let before := bounds.simplex.work
      let result := do
        if bounds.cuts.size ≥ Bounds.maxCuts then return (false, bounds)
        let (found, cut) :=
          bounds.cut ctx.arithmetic ctx.problem ctx.sorts ctx.linears s.doms s.trail.size
        let (equal, cut) ← cutClasses ctx s cut cut
        if ctx.arithmetic.realProducts.isEmpty then return (found || equal, cut)
        let (real, cut) := cut.cutReal ctx.arithmetic ctx.problem ctx.graph s.doms s.trail.size
        if found || equal || real then return (true, cut)
        return cut.cutPowers ctx.arithmetic ctx.graph s.doms s.trail.size
      match result with
      | .error conflict => (true, { s with bounds, conflict := some conflict })
      | .ok (found, bounds) => (found, { s with
          work := s.work + (bounds.simplex.work - before) + ctx.arithmetic.products.size +
            ctx.arithmetic.factorings.size, bounds })
    if (← get).conflict.isSome then return
    if !found then break
    checkLinear
    settle
  if (← get).conflict.isNone then let _ ← diveIn

/-- The most times to cut a cell because of numbers that are not integers. -/
def maxRowRounds : Nat := 10

/-- Add cuts until the simplex has a solution in integers, or none, or for some time. -/
def checkRows : SearchM Unit := do
  let ctx ← read
  for _ in [0:maxRowRounds] do
    if (← get).conflict.isSome then return
    let found ← modifyGet fun s =>
      let bounds := s.bounds
      let s := { s with bounds := default }
      let before := bounds.simplex.work
      let (found, bounds) := if bounds.cuts.size ≥ Bounds.maxCuts then (false, bounds) else
        bounds.cutRows ctx.arithmetic ctx.problem ctx.sorts ctx.linears s.doms s.trail.size
      (found, { s with work := s.work + (bounds.simplex.work - before) + 1, bounds })
    if !found then return
    checkLinear
    settle

/-- A split of the values of an argument of a product that is wrong in the solution of the
simplex: the argument with the fewest values, or if none has two bounds, the one closest to
`0`. The split is at its value in the solution, or further from `0` if it has no bound
there, so that such splits soon end. -/
def wrongProduct (ctx : Context) (s : Search) : Option (Nat × Dom) := Id.run do
  let value := s.bounds.valueOf ctx.arithmetic
  let mut best : Option (Bool × Nat × Nat × Rat) := none
  for q in ctx.arithmetic.products do
    let (x, y) := (value q.first, value q.second)
    if value (.term q.node) == x * y then continue
    for (t, x) in [(q.a, x), (q.b, y)] do
      let I := (s.doms.getD t .any).itv
      if I.point?.isSome || ctx.greatest < 4 * x.floor.natAbs then continue
      let (open_, size) := match I with
        | ⟨some l, some h⟩ => (false, (h - l).toNat)
        | _ => (true, x.floor.natAbs)
      let better := best.all fun (o, n, _) => if o == open_ then size < n else o
      if better then best := some (open_, size, t, x)
  let some (_, _, t, x) := best | return none
  let I := (s.doms.getD t .any).itv
  let n := closest x.floor I
  if I.hi == some n then return some (t, .num (.atLeast n))
  match I with
  | ⟨some l, none⟩ => return some (t, .num (.atMost (max n (2 * l.natAbs))))
  | ⟨none, some h⟩ => return some (t, .num (.atLeast (min n (-2 * h.natAbs))))
  | _ => return some (t, .num (.atMost n))

/-- A bound for a term that has a value that is not an integer. It is the integer next to the value
on the side of `0`: with bounds on the other side, the values can grow without end. -/
def integral (x : Rat) : Dom :=
  .num (if x < 0 then .atLeast x.ceil else .atMost x.floor)

/-- What to do about a product that is wrong in the solution of the simplex. -/
def wrongValue (ctx : Context) (s : Search) (wrongMultiple : Option ((Nat × Dom) ⊕ Request)) :
    Option ((Nat × Dom) ⊕ Request) :=
  wrongMultiple <|>
    ((wrongProduct ctx s) <|> s.bounds.splitPower ctx.arithmetic s.doms).map .inl

/-- A term with a value that is not an integer, and that value. -/
def fractional (a : Arithmetic) (s : Search) : Option (Nat × Rat) :=
  a.termOf.size.fold (init := none) fun v _ found =>
    match found, a.termOf[v] with
    | none, some t =>
      let x := s.bounds.simplex.valueAt v
      if x.den == 1 || s.bounds.simplex.isReal[v]! then none else some (t, x)
    | _, _ => found

/-- The same for a sum that the search has split on before: the one that was tried least often. -/
def fractionalSum (ctx : Context) (s : Search) : Option (Nat × Rat) :=
  ctx.graph.splits.foldl (init := none) fun found i =>
    let x := s.bounds.valueOf ctx.arithmetic ctx.graph.linears[i]!
    if x.den == 1 then found
    else if found.any fun (j, _) => s.tried.getD j 0 ≤ s.tried.getD i 0 then found
    else some (i, x)

/-- The highest degree of a product of products to ask for. A term can equal a product of itself, so
there is no end without this. -/
def maxDegree : Nat := 4

/-- How many sums to split on once before new products. There can be a new sum after each split, so
that a model would not be found if they always came first. -/
def maxFirst : Nat := 8

/-- The most equations to use for products with a common factor, and how far to look for them. -/
def maxRelated : Nat := 200
def maxDistance : Nat := 4

/-- Expressions about products and few other terms: those that are `0` or are compared with a number
in the cell, where equations replace the terms that are neither products nor remainders. One term
stands for all that are equal to it, and a number for those that have one value. `better t u` says to
use the product `t` in place of `u` if they are equal. -/
def relations (ctx : Context) (s : Search) (isProduct : Nat → Bool)
    (better : Nat → Nat → Bool) : List Linear := Id.run do
  let a := ctx.arithmetic
  let g := ctx.graph
  -- Without functions there are no classes, so that each term is alone in its own.
  let root (t : Nat) : Nat := s.classes.root.getD t t
  let equal (t : Nat) : Array Nat := s.classes.terms.getD t #[t]
  let standard (x : Linear) : Linear :=
    x.terms.foldl (init := { const := x.const }) fun x (t, c) =>
      match s.doms[t]!.itv.point? with
      | some k => { x with const := x.const + c * k }
      | none => x.add ((Linear.term (root t)).scale c)
  let difference (i : Nat) : Linear := match g.nodes[i]!.args with
    | [b, c] => standard (g.linears[b]!.sub g.linears[c]!)
    | _ => {}
  -- The equations that hold and have a term in common with the products, or with one of these.
  let mut left := a.equations.filterMap fun i =>
    if s.doms[i]!.itv.isTrue then some (difference i) else none
  let mut new := (a.products.map (root ·.node)).toList.eraseDups
  let mut near : Std.HashSet Nat := {}
  let mut equations := #[]
  for _ in [0:maxDistance] do
    let mut found := #[]
    for t in new do
      if near.contains t then continue
      near := near.insert t
      for u in equal t do
        if g.linears[u]! != .term u then
          found := found.push ((Linear.term t).sub (standard g.linears[u]!))
    let (touched, rest) := left.partition fun x => x.terms.any fun (t, _) => near.contains t
    found := (found ++ touched).filter (!·.terms.isEmpty)
    if found.isEmpty || equations.size + found.size > maxRelated then break
    equations := equations ++ found
    new := found.toList.flatMap (·.terms.map (·.1))
    left := rest
  -- What terms are equal to.
  let mut solved : List (Nat × Linear) := []
  let replace (x : Linear) (t : Nat) (y : Linear) : Linear := match x.terms.lookup t with
    | some c => (x.sub ((Linear.term t).scale c)).add (y.scale c)
    | none => x
  let mut found := []
  for x in equations do
    let x := solved.foldl (init := x) fun x (t, y) => replace x t y
    let pivot := x.terms.find? fun (t, c) =>
      c.natAbs == 1 && !isProduct t &&
        !(equal t).any fun u => g.nodes[u]!.op matches .remainder | .mod _
    match pivot with
    | some (t, c) =>
      -- `c * t + rest = 0`, so `t = -c * rest`.
      let y := (x.sub ((Linear.term t).scale c)).scale (-c)
      solved := (t, y) :: solved.map fun (u, z) => (u, replace z t y)
    | none => match x with
      -- One product stands for two that are equal.
      | ⟨0, [(t, c), (u, d)]⟩ =>
        if c + d == 0 then
          let (t, u) := if better u t then (u, t) else (t, u)
          solved := (u, .term t) :: solved.map fun (v, z) => (v, replace z u (.term t))
        else found := x :: found
      | _ => if x.terms.length > 1 then found := x :: found
  for i in a.comparisons do
    if (s.doms[i]!.point?).isSome then
      let x := difference i
      if x.terms.any fun (t, _) => near.contains t then
        found := (solved.foldl (init := x) fun x (t, y) => replace x t y) :: found
  return found

/-- What a product is besides a factor: a term, or what to ask for if there is no product of the two. -/
abbrev Cofactor := Nat ⊕ Request

/-- For each class of equal products, one of them, and its factors that have a sign in the cell and
are not `0` in the solution of the simplex. Each is named by its class. Only a product is sure to
have a variable in the simplex, not each term that equals it. -/
def signedFactors (ctx : Context) (s : Search) :
    Std.HashMap Nat (Nat × List (Nat × Cofactor)) := Id.run do
  let g := ctx.graph
  let root (t : Nat) : Nat := s.classes.root.getD t t
  let signed (b : Nat) : Bool :=
    let I := s.doms[b]!.itv
    (I.lo.any (0 ≤ ·) || I.hi.any (· ≤ 0)) && s.bounds.valueOf ctx.arithmetic g.linears[b]! != 0
  let mut factors : Std.HashMap Nat (Nat × List (Nat × Cofactor)) := {}
  for q in ctx.arithmetic.products do
    let mut found : List (Nat × Cofactor) := []
    for (b, t) in if q.a == q.b then [(q.a, q.a)] else [(q.a, q.b), (q.b, q.a)] do
      if signed b then found := (root b, .inl t) :: found
    -- A product of products has more factors.
    if let [(m, 1)] := g.polynomials[q.node]! then
      if 2 < m.length && m.length ≤ maxDegree then
        for b in m.eraseDups do
          if signed b && found.all (·.1 != root b) then
            let rest := m.erase b
            let there := g.products[rest]?.filter fun t =>
              g.index.contains ⟨.mul, [b, t]⟩ || g.index.contains ⟨.mul, [t, b]⟩
            found := (root b, (there.map .inl).getD (.inr (.factor b rest))) :: found
    let (node, before) := factors.getD (root q.node) (q.node, [])
    let new := found.filter fun (b, other) => match before.lookup b with
      | none => true
      | some old => (old matches .inr _) && other matches .inl _
    factors := factors.insert (root q.node)
      (node, new ++ before.filter fun (b, _) => new.all (·.1 != b))
  return factors

/-- A split for products with a common factor `b` that are wrong in the solution of the simplex. Where
an expression that matters has a sum `c₁ * (b * t₁) + c₂ * (b * t₂) + …`, that is `b * x` for the sum
`x = c₁ * t₁ + c₂ * t₂ + …`. If its value is between `k * b` and `(k + 1) * b`, then `x ≤ k` and
`x ≥ k + 1` are both false there: multiplied by `b`, they say so. If the simplex does not know `x`,
this asks for it. Of several sums, it takes the one that was tried least often: most have no bounds, so
that splits on them have no end. -/
def wrongMultiple (ctx : Context) (s : Search) : Option ((Nat × Dom) ⊕ Request) := Id.run do
  let a := ctx.arithmetic
  if !ctx.rich || a.products.size < 2 then return none
  let g := ctx.graph
  let value := s.bounds.valueOf a
  if (fractional a s).isNone &&
    a.products.all fun q => value (.term q.node) == value q.first * value q.second then return none
  let factors := signedFactors ctx s
  let factorsOf (v : Nat) : List (Nat × Cofactor) := (factors[v]?.map (·.2)).getD []
  let better (t u : Nat) : Bool := (factorsOf u).length < (factorsOf t).length
  let mut best : Option (List Nat × Linear × Int × Bool) := none
  let mut missing : Option Request := none
  for e in relations ctx s factors.contains better do
    let mut groups : List (Nat × List (Nat × Cofactor × Int)) := []
    for (v, c) in e.terms do
      for (b, u) in factorsOf v do
        groups := match groups.find? (·.1 == b) with
          | some (_, ts) => (b, (v, u, c) :: ts) :: groups.filter (·.1 != b)
          | none => (b, [(v, u, c)]) :: groups
    for (b, ts) in groups do
      if ts.length < 2 then continue
      let gcd : Int := ts.foldl (fun n (_, _, c) => Int.gcd n c) 0
      let absent := ts.findSome? fun (_, u, _) => match u with
        | .inl _ => none
        | .inr request => some request
      if absent.isSome then
        missing := missing <|> absent
        continue
      let ts := ts.filterMap fun (v, u, c) => match u with
        | .inl u => some (v, u, c / gcd)
        | .inr _ => none
      let x : Linear := ts.foldl (init := {}) fun x (_, u, c) => x.add (g.linears[u]!.scale c)
      if x.terms.length < 2 then continue
      let now := value x
      let whole : Rat := ts.foldl (init := 0) fun n (v, _, c) =>
        n + (c : Rat) * value (.term (factors.getD v (v, [])).1)
      let should := whole / value g.linears[b]!
      if now == should && now.den == 1 then continue
      let k := if now ≥ should then should.floor else should.ceil - 1
      if ctx.greatest < 4 * k.natAbs then continue
      -- The first coefficient is positive, so that there is one term for `x` and `-x`.
      let sign : Int := if (x.terms.headD (0, 0)).2 < 0 then -1 else 1
      let sum := { x.scale sign with const := 0 }
      let k' := if sign == 1 then k - x.const else x.const - k - 1
      let mut score := [0, x.terms.length, k.natAbs]
      if let some i := g.linear? sum then
        let I := s.doms[i]!.itv
        if I.hi.any (· ≤ k') || I.lo.any (k' < ·) then continue
        score := [s.tried.getD i 0, x.terms.length, k.natAbs]
      if best.all (score < ·.1) then
        best := some (score, sum, k', (now ≥ should) == (sign == 1))
  if let some request := missing then return some (.inr request)
  let some (_, sum, k, up) := best | return none
  if let some i := g.linear? sum then
    if g.splits.contains i then
      return some (.inl (i, .num (if up then .atLeast (k + 1) else .atMost k)))
  return some (.inr (.sum sum))

/-- A comparison to split on, because the candidate makes two integers equal that have to
be different. Two bit-vectors are told apart by a bit instead. -/
def violated (ctx : Context) (s : Search) : Option Nat :=
  let values := ctx.problem.values (candidate ctx.problem ctx.arithmetic s true)
  let undecided (t : Nat) : Bool := (s.doms.getD t .any).point?.isNone
  ctx.comparisons.findSome? fun (i, j, k) =>
    match ctx.problem.nodes[i]!.args with
    | [a, b] =>
      if ctx.sorts[a]! matches some .int | some .real && (s.doms.getD i .any).itv.isFalse &&
        values[a]! == values[b]! && undecided j && undecided k
      then some j else none
    | _ => none

/-- The classes of the factors of products that are wrong in the solution of the simplex. -/
def wrongFactors (ctx : Context) (s : Search) : Std.HashSet Nat := Id.run do
  let mut found := {}
  if ctx.equations.enabled then
    let value := s.bounds.valueOf ctx.arithmetic
    for q in ctx.arithmetic.products do
      if value (.term q.node) != value q.first * value q.second then
        found := (found.insert s.classes.root[q.a]!).insert s.classes.root[q.b]!
  return found

/-- Whether the cell has to agree with the value of a node: an assertion needs it, or it is an
equation that was asked for. -/
def matters (ctx : Context) (s : Search) (i : Nat) : Bool :=
  !ctx.justify || s.relevant[i]! || ctx.graph.shared.contains i

/-- A comparison to split on, because two integers have to be different, and

* they are equal in the solution of the simplex, or
* they are factors of products that are wrong in it. Their order is an inequality, which can be
  multiplied by others.

If `words` is true, this is about bit-vectors instead, of which both are sums or fields. -/
def separate (ctx : Context) (s : Search) (words : Bool := false) : Option Nat :=
  let numeric (t : Nat) : Bool := match ctx.sorts[t]! with
    | some .int | some .real => !words
    | some (.word _) => words &&
      (ctx.graph.index.contains ⟨.wordToInt, [t]⟩ || ctx.linears[t]!.terms.isEmpty)
    | _ => false
  let undecided (t : Nat) : Bool := s.doms[t]!.point?.isNone
  let factors := wrongFactors ctx s
  ctx.comparisons.findSome? fun (i, j, k) =>
    if !s.doms[i]!.itv.isFalse || !undecided j || !undecided k then none
    else if !ctx.graph.nodes[i]!.args.all numeric then none
    else if !matters ctx s i then none
    else match ctx.graph.nodes[i]! with
      | ⟨.eq, [a, b]⟩ =>
        let x := ctx.linears[a]!.sub ctx.linears[b]!
        let multiplied := !factors.isEmpty && !x.terms.isEmpty &&
          x.terms.all fun (t, _) => factors.contains s.classes.root[t]!
        let same := if ctx.sorts[a]! == some .real then numberIn ctx s a == numberIn ctx s b
          else solutionOf ctx s x == some 0
        if multiplied || same then some (if s.phase[j]! then k else j)
        else none
      | _ => none

/-- The pairs of terms that have to be different because of the node `i`. -/
def differing (ctx : Context) (s : Search) (i : Nat) : List (Nat × Nat) :=
  let d := s.doms[i]!.itv
  if !matters ctx s i then []
  else match ctx.graph.nodes[i]! with
    | ⟨.eq, [a, b]⟩ => if d.isFalse then [(a, b)] else []
    | ⟨.distinct, args⟩ =>
      if d.isTrue then args.zipIdx.flatMap fun (a, k) => (args.drop (k + 1)).map (a, ·) else []
    | _ => []

/-- What terms of a datatype need, because they have to be different or have few values: a
constructor to split on for one that can have several, or else to be what theirs builds. -/
def incomplete (ctx : Context) (s : Search) : Option (Nat × Dom) × List Request := Id.run do
  let mut terms := ctx.enumerated.toList.filter (matters ctx s)
  for i in ctx.structural do
    for (a, b) in differing ctx s i do
      if !s.doms[a]!.disjoint s.doms[b]! then terms := a :: b :: terms
  let mut seen : Std.HashSet Nat := {}
  let mut found := []
  for t in terms do
    let r := s.classes.root[t]!
    if seen.contains r || s.classes.built[r]!.isSome then continue
    seen := seen.insert r
    match s.doms[t]!, s.doms[t]!.single? with
    | _, some (.constructor c) => found := .unfold t c :: found
    | .oneOf n set, none => return (some (t, .oneOf n (2 ^ Bits.lowestOne set)), [])
    | _, _ => pure ()
  return (none, found.reverse)

/-- What the cell needs to know of the elements of arrays: those that are written, those that are
read before or after that, those of a given model, and one that shows that two arrays are
different. -/
def missingElements (ctx : Context) (s : Search) : List Request := Id.run do
  let g := ctx.graph
  let u := g.uses
  if u.writes.isEmpty && u.arrays.isEmpty && (g.model.isNone || u.reads.isEmpty) then return []
  let root (t : Nat) : Nat := s.classes.root[t]!
  let mut found := []
  for e in u.arrays do
    if matters ctx s e && s.doms[e]!.itv.isFalse && !g.asked.contains (e, e) then
      found := .difference e :: found
  -- The nodes that write an array or are written, by the classes of both.
  let mut writes : Std.HashMap Nat (List (Nat × Nat)) := {}
  for w in u.writes do
    if !matters ctx s w then continue
    unless g.asked.contains (w, w) do found := .written w :: found
    if let [a, i, _] := g.nodes[w]!.args then
      let add (m : Std.HashMap Nat (List (Nat × Nat))) (t : Nat) :=
        m.alter (root t) fun l => some ((w, i) :: l.getD [])
      writes := add writes w
      if root a != root w then writes := add writes a
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for r in u.reads do
    if !matters ctx s r then continue
    if let [b, j] := g.nodes[r]!.args then
      for (w, i) in writes.getD (root b) [] do
        if root i == root j || seen.contains (w, root j) then continue
        seen := seen.insert (w, root j)
        let known := (g.kept.getD w []).any fun (k, o) =>
          root k == root j && (matters ctx s o || g.asked.contains (r, o))
        unless known do found := .kept w j r :: found
      if g.model.isSome && (g.value b).isNone then
        if let some t := s.classes.terms[root b]!.find? fun t => (g.value t).isSome then
          let known := match g.index[(⟨.read, [t, j]⟩ : Node)]? with
            | some n => matters ctx s n || g.asked.contains (r, n)
            | none => false
          unless known do found := .known t r :: found
  return found.reverse

/-- A node that says that an element is as before, where that is not known, and neither is whether
something was written there. -/
def undecidedElement (ctx : Context) (s : Search) : Option Nat :=
  if ctx.justify then none
  else ctx.graph.uses.writes.findSome? fun w =>
    (ctx.graph.kept.getD w []).findSome? fun (_, o) =>
      match ctx.graph.nodes[o]!.args with
      | [q, c] =>
        if s.doms[q]!.point?.isNone && s.doms[c]!.point?.isNone then some q else none
      | _ => none

/-- A divisor that can still be on both sides of `0`, or `0` and something else, with a side to
split on. The axioms about a division say nothing before that is known. -/
def undecidedDivisor (ctx : Context) (s : Search) : Option (Nat × Dom) :=
  ctx.divisions.findSome? fun i =>
    if ctx.justify && !s.relevant[i]! then none
    else do
      let b ← ctx.graph.nodes[i]!.args[1]?
      let I := s.doms[b]!.itv
      if I.lo.any (1 ≤ ·) || I.hi.any (· ≤ -1) || I.point? == some 0 then none
      else some (b, .num (if I.hi.all (1 ≤ ·) then .atLeast 1 else .atMost (-1)))

/-- Divisions by a term that equals a literal in the cell. The division by the literal is linear, and
the two are equal because their arguments are. -/
def knownDivisions (ctx : Context) (s : Search) : List Request := Id.run do
  let g := ctx.graph
  let mut found := []
  for i in ctx.divisions do
    if !matters ctx s i then continue
    if let ⟨op, [a, b]⟩ := g.nodes[i]! then
      if g.nodes[b]!.op matches .int _ then continue
      if let some k := s.doms[b]!.itv.point? then
        if let some c := g.index[(⟨.int k, []⟩ : Node)]? then
          if k != 0 && !g.index.contains ⟨op, [a, c]⟩ then found := .divide i k :: found
  return found.reverse

/-- What stands for the values of terms in a cell. -/
structure Codes where
  /-- By the root of a class. -/
  known : Std.HashMap Nat Nat := {}
  /-- By the number of a constructor and what stands for its arguments. Terms of different sorts can
  have the same code. -/
  built : Std.HashMap (Nat × List Nat) Nat := {}

/-- A number for a fraction. Even ones are left for classes. -/
def codeOfRat (x : Rat) : Nat :=
  let n := if 0 ≤ x.num then 2 * x.num.toNat else 2 * (-x.num).toNat + 1
  if x.den == 1 then 4 * n + 1
  else 4 * (if n < x.den then x.den * x.den + n else n * n + n + x.den) + 3

/-- The fields of a term of a datatype whose constructor has the index `c`, if there are terms
for all of them. -/
def fieldsOf (ctx : Context) (s : Search) (d : Datatype) (c t : Nat) : Option (List Nat) := do
  let r := s.classes.root[t]!
  match s.classes.built[r]! with
  | some k => return ctx.graph.nodes[k]!.args
  | none =>
    let mut found := Array.replicate (← d.fields c).length none
    for u in s.classes.terms[r]! do
      for i in ctx.equations.users[u]! do
        if let .select e c' k := ctx.graph.nodes[i]!.op then
          if c == c' && d == e then found := found.set! k (some i)
    found.toList.mapM id

/-- What stands for the value of a term: the number in the solution of the simplex, or else
the class. Classes that one constructor builds from equal fields have the same. -/
partial def codeOf (ctx : Context) (s : Search) (t : Nat) : StateM Codes Nat := do
  let r := s.classes.root[t]!
  match ctx.graph.sorts[t]! with
  | some .bool => if let some n := s.doms[t]!.point? then return codeOfRat n
  | some .int | some .real | some (.word _) =>
    if ctx.equations.member[t]! then
      if let some x := numberIn ctx s t then return codeOfRat x
  | some (.datatype d) =>
    if let some code := (← get).known[r]? then return code
    modify fun codes => { codes with known := codes.known.insert r (2 * r) }
    if let some (.constructor c) := s.doms[t]!.single? then
      if let some fields := fieldsOf ctx s d c t then
        let fields ← fields.mapM (codeOf ctx s)
        return ← modifyGet fun codes =>
          let key := (c, fields)
          let code := codes.built.getD key (2 * r)
          (code, { known := codes.known.insert r code, built := codes.built.insertIfNew key code })
  | _ => pure ()
  return 2 * r

/-- Terms that have equal values in the solution of the simplex, where a function would then
have equal arguments and different values, or a constructor would build what has to be
different. If there is an equation between two of them that is undecided, this is only the first one
found, with the place in `Graph.numeric` where to go on. -/
def shared (ctx : Context) (s : Search) : Option (Nat × Nat) × List (Nat × Nat) := Id.run do
  let g := ctx.graph
  if ctx.equations.numbers.isEmpty && ctx.structural.isEmpty then return (none, [])
  let differ (a b : Nat) : Bool := s.classes.root[a]! != s.classes.root[b]!
  let undecided (a b : Nat) : Option Nat :=
    (g.equation a b).filter (s.doms[·]!.point?.isNone)
  let mut codes : Codes := {}
  let mut found := []
  for i in ctx.structural do
    for (a, b) in differing ctx s i do
      let (x, codes') := (codeOf ctx s a).run codes
      let (y, codes') := (codeOf ctx s b).run codes'
      codes := codes'
      if x == y then
        if let (some j, some k) := (s.classes.built[s.classes.root[a]!]!, s.classes.built[s.classes.root[b]!]!) then
          let fields := g.nodes[j]!.args.zip g.nodes[k]!.args
          if let some (a, b) := fields.find? fun (a, b) => differ a b then
            if let some e := undecided a b then return (some (e, s.compared), [])
            found := (a, b) :: found
  -- Equal arguments of other sorts are in one class, so that only these functions matter.
  let count := g.numeric.size
  for k in [0:count] do
    let place := (s.compared + k) % count
    let h := g.numeric[place]!
    let applications := if ctx.justify then s.byHead[h]! else
      g.uses.applications.filter (g.head[·]! == h)
    if applications.size < 2 then continue
    let mut first : Std.HashMap (List Nat) Nat := {}
    for i in applications do
      let args := g.nodes[i]!.args
      let (key, codes') := (args.mapM (codeOf ctx s)).run codes
      codes := codes'
      match first[key]? with
      | none => first := first.insert key i
      | some j =>
        if !differ i j then continue
        let (x, codes') := (codeOf ctx s i).run codes
        let (y, codes') := (codeOf ctx s j).run codes'
        codes := codes'
        if x == y then continue
        if let some (a, b) := (args.zip g.nodes[j]!.args).find? fun (a, b) => differ a b then
          if let some e := undecided a b then return (some (e, place), [])
          found := (a, b) :: found
  return (none, found.reverse)

/-- The most products to ask for at once. -/
def maxProducts : Nat := 20

/-- Products that would be of use, because the solution of the simplex is wrong about one that there
is. That is so if

* a factor of that one equals a sum or a product, so that this is a sum of other products, or
* two inequalities can be multiplied once the product is there, and the solution violates that.

If `new` is false, then the products of the second kind have to equal others. If it is true, they
have to be right in the solution so far, but there can be no term for them. All factors are terms
that are factors already. -/
def missingProducts (ctx : Context) (s : Search) (new : Bool := false) :
    List (Nat × Nat) := Id.run do
  let a := ctx.arithmetic
  if !ctx.equations.enabled || a.products.isEmpty then return []
  let g := ctx.graph
  let value := s.bounds.valueOf a
  let root (t : Nat) : Nat := s.classes.root[t]!
  let known (t u : Nat) : Bool := g.index.contains ⟨.mul, [t, u]⟩ || g.index.contains ⟨.mul, [u, t]⟩
  let degree (t : Nat) : Nat := g.polynomials[t]!.foldl (fun n (m, _) => max n m.length) 0
  let mut found := []
  let mut wrong := []
  for q in a.products do
    if value (.term q.node) == value q.first * value q.second then continue
    wrong := (root q.a, root q.b) :: wrong
    for (t, u) in [(q.a, q.b), (q.b, q.a)] do
      -- Terms with one polynomial have the same products.
      let terms := s.classes.terms[root t]!
      let mut seen : List Polynomial := terms.toList.filterMap fun t' =>
        if known t' u then some g.polynomials[t']! else none
      for t' in terms do
        let useful := g.nodes[t']!.op matches .mul || g.linears[t']! != .term t'
        if useful && !g.linears[t']!.terms.isEmpty && !seen.contains g.polynomials[t']! &&
            degree t' + degree u ≤ maxDegree then
          seen := g.polynomials[t']! :: seen
          found := (t', u) :: found
  -- The products by the classes of their factors.
  let classes := a.products.foldl (init := ({} : Std.HashMap (Nat × Nat) Nat)) fun m q =>
    (m.insert (root q.a, root q.b) q.node).insert (root q.b, root q.a) q.node
  let roots := a.factors.foldl (init := ({} : Std.HashSet Nat)) fun m t => m.insert (root t)
  let about (x : Linear) : Bool := x.terms.all fun (t, _) => roots.contains (root t)
  let factors := Bounds.factorsIn a g.linears s.doms (a.sums.filter (about g.linears[·]!)) <|
    (Array.range a.bounds.size).filter (about a.bounds[·]!.expression)
  -- What a product has too much in the solution.
  let excess (t u : Nat) : Option Rat :=
    match classes[(root t, root u)]? with
    | some node => some (value (.term node) - value (.term t) * value (.term u))
    | none => if new then some 0 else none
  for (i, j) in Bounds.suspects factors wrong root do
    if found.length ≥ maxProducts then break
    let (_, _, x) := factors[i]!
    let (_, _, y) := factors[j]!
    let some e := x.terms.foldl (init := some (value x * value y)) fun e (t, a) =>
      y.terms.foldl (init := e) fun e (u, b) => do return (← e) + ((a * b : Int) : Rat) * (← excess t u)
      | continue
    if e < 0 then
      for (t, _) in x.terms do
        for (u, _) in y.terms do
          if !known t u && !found.contains (t, u) then found := (t, u) :: found
  return found.eraseDups.take maxProducts

/-- The number that a value stands for. -/
def numberOf : Option Val → Int
  | some (.bool b) => if b then 1 else 0
  | some (.int n) => n
  | some (.word _ x) => x.toNat
  | _ => 0

/-- A term and a domain to split on, because node `i` has a value that is not in its domain.
The split is about an argument, and if that is a bit-vector, about the bit that matters
most. -/
def splitFor (ctx : Context) (s : Search) (number : Nat → Int) (i : Nat) : Option (Nat × Dom) := do
  let n := ctx.problem.nodes[i]!
  let d := s.doms.getD i .any
  let unknown (t : Nat) : Nat := match ctx.sorts.getD t none with
    | some (.word w) =>
      let b := (s.doms.getD t .any).bits
      Bits.diff (Bits.mask w) (b.ones ||| b.zeros)
    | _ => 0
  let fix (t bit : Nat) (value : Bool) : Nat × Dom :=
    (t, .num .top (if value then ⟨bit, 0⟩ else ⟨0, bit⟩))
  let current (t bit : Nat) : Bool := (number t).toNat &&& bit != 0
  let highest (t : Nat) (flip : Bool) : Option (Nat × Dom) :=
    let u := unknown t
    if u = 0 then none
    else let bit := 2 ^ u.log2; some (fix t bit (current t bit != flip))
  -- The bits that are not as they have to be.
  let wrong := Bits.diff d.bits.ones (number i).toNat ||| (d.bits.zeros &&& (number i).toNat)
  let value : Option (Nat × Dom) := do
    let t ← n.args.find? fun t =>
      ctx.sorts[t]!.any (· matches .bool | .int | .word _) && (s.doms.getD t .any).point?.isNone
    let v := number t
    return (t, .num (if (s.doms.getD t .any).itv.hi == some v then .atLeast v else .atMost v))
  let lowest := do
    -- The lowest bits decide about the lowest wrong bit of a sum or a product.
    guard (wrong != 0)
    let places := n.args.filterMap fun t =>
      let u := unknown t
      if u = 0 then none else some (Bits.lowestOne u, t)
    let (k, t) ← places.foldl (init := none) fun (best : Option (Nat × Nat)) p =>
      if best.all (p.1 < ·.1) then some p else best
    guard (k ≤ Bits.lowestOne wrong)
    return fix t (2 ^ k) (current t (2 ^ k))
  -- A bit in which two bit-vectors differ that have to, or else its value.
  let difference (a b : Nat) : Option (Nat × Dom) := do
    let some (.word w) := ctx.sorts.getD a none | none
    let z ← ctx.graph.index[(⟨.wordBinary .xor w, [a, b]⟩ : Node)]?
    let ones := (s.doms.getD z .any).bits.ones
    if ones = 0 then
      guard (unknown z != 0)
      return fix z (2 ^ (unknown z).log2) true
    let bit := 2 ^ ones.log2
    let t ← [a, b].find? (unknown · &&& bit != 0)
    return fix t bit (current t bit)
  let split : Option (Nat × Dom) := match n.op, n.args with
  | .wordBinary .add _, _ | .wordBinary .mul _, _ => lowest <|> value
  | .wordBinary .and _, [a, b] | .wordBinary .or _, [a, b] | .wordBinary .xor _, [a, b] =>
    let bit := 2 ^ Bits.lowestOne wrong
    if wrong != 0 && unknown a &&& bit != 0 then some (fix a bit (current a bit))
    else if wrong != 0 && unknown b &&& bit != 0 then some (fix b bit (current b bit)) else value
  | .wordLt, [a, b] => highest (if d.itv.isTrue then b else a) true <|> highest a false <|>
      highest b false <|> value
  | .eq, [a, b] => (if d.itv.isFalse then difference a b else none) <|> highest a d.itv.isFalse <|> highest b d.itv.isFalse <|> value
  | .ite, _ => value
  | _, _ => n.args.findSome? (highest · false) <|> value
  split

/-- A split for the first term that the candidate gives a value outside of its domain. -/
def mismatch (ctx : Context) (s : Search) : Option (Nat × Dom) := do
  let values := ctx.problem.values (candidate ctx.problem ctx.arithmetic s true)
  let number (i : Nat) : Int := numberOf values[i]!
  let i ← (List.range ctx.problem.nodes.size).find? fun i =>
    values[i]!.isSome && !(s.doms.getD i .any).has (number i)
  splitFor ctx s number i

/-- The same for the operators on bit-vectors alone. Every other bit-vector gets a value from
its domain, so this also applies when functions or quantifiers rule out a model. -/
def mismatchedWord (ctx : Context) (s : Search) : Option (Nat × Dom) := Id.run do
  let mut values : Std.HashMap Nat Val := {}
  for i in ctx.words do
    let n := ctx.graph.nodes[i]!
    let d := s.doms[i]!
    let current := values
    let value (t : Nat) : Option Val :=
      if ctx.graph.sorts[t]! == some .bool then s.doms[t]!.point?.map (.bool <| · != 0) else current[t]?
    let computed := if n.op matches .const .. then none else n.args.mapM value >>= n.op.eval {}
    if let some v := computed then
      if (!ctx.justify || s.relevant[i]!) && !d.has (numberOf v) then
        let number (t : Nat) : Int := numberOf (if t == i then some v else value t)
        if let some split := splitFor ctx s number i then return some split
    if let some (.word w) := ctx.graph.sorts[i]! then
      values := values.insert i
        (computed.getD (.word w (wordFrom w d (suggestion ctx.arithmetic s i).floor)))
  return none

/-- Two arrays that have to be different for `a` and `b` to be: these terms, or parts of what they
are built from. -/
partial def arraysOf (ctx : Context) (s : Search) (a b : Nat) : Option (Nat × Nat) :=
  let (r, r') := (s.classes.root.getD a a, s.classes.root.getD b b)
  if r == r' then none
  else if ctx.graph.sorts[a]! matches some (.array ..) then some (a, b)
  else match s.classes.built.getD r none, s.classes.built.getD r' none with
    | some i, some j =>
      let (m, n) := (ctx.graph.nodes[i]!, ctx.graph.nodes[j]!)
      if m.op == n.op then (m.args.zip n.args).findSome? fun (x, y) => arraysOf ctx s x y else none
    | _, _ => none

/-- What to do about the first term that does not get the value that it has in the cell: split on
something, or ask for the equation between two arguments. -/
def repair (ctx : Context) (s : Search) (b : Build) : Option ((Nat × Dom) ⊕ Request) :=
  let compare (u v : Nat) : Option ((Nat × Dom) ⊕ Request) :=
    match ctx.graph.equation u v with
    | none => some (.inr (.equation u v))
    | some e => if s.doms[e]!.point?.isNone then some (.inl (e, .bool true)) else none
  b.wrong.findSome? fun
    | .value i =>
      match ctx.graph.nodes[i]! with
      | ⟨.select _ c _, [x]⟩ | ⟨.test _ c, [x]⟩ => match s.doms[x]! with
        | .oneOf n set =>
          if set != 2 ^ set.log2 then
            if set.testBit c then some (.inl (x, .oneOf n (2 ^ c))) else none
          else if set == 2 ^ c && s.classes.built[s.classes.root[x]!]!.isNone then
            some (.inr (.unfold x c))
          else none
        | _ => none
      | _ =>
        let arrays := (differing ctx s i).findSome? fun (x, y) =>
          if b.values[x]! == b.values[y]! then arraysOf ctx s x y else none
        match arrays with
        | some (u, v) => compare u v
        | none => (splitFor ctx s (fun t => numberOf (b.values[t]!)) i).map .inl
    | .equal u v => compare u v

/-- The most equations between bit-vectors to look at together. -/
def maxLines : Nat := 500

/-- A cover that fails in the cell, because the equations between bit-vectors that hold there
imply one that does not, or are contradictory. Each one is solved modulo `2 ^ w` for a term with
an odd coefficient, which is replaced in those that follow. -/
def combine (ctx : Context) (s : Search) : Option (Cover × Axiom) := Id.run do
  let g := ctx.graph
  let mut lines : Array (Nat × Nat × Linear) := #[]
  let mut goals : Array (Nat × Nat × Linear) := #[]
  for i in ctx.words do
    let ⟨.eq, [a, b]⟩ := g.nodes[i]! | continue
    let some (.word w) := g.sorts[a]! | continue
    let x := (g.sums[a]!.sub g.sums[b]!).wrap w
    let d := s.doms[i]!.itv
    if x.terms.isEmpty then continue
    if d.isTrue then lines := lines.push (i, w, x)
    else if d.isFalse then goals := goals.push (i, w, x)
  if lines.isEmpty || lines.size > maxLines then return none
  -- For each term that was solved for, when that was, its equation, and what it is a sum of.
  let mut solved : Std.HashMap (Nat × Nat) (Nat × Linear × Linear) := {}
  let reduce (solved : Std.HashMap (Nat × Nat) (Nat × Linear × Linear)) (i w : Nat)
      (x : Linear) : Linear × Linear := Id.run do
    let mut (x, from_) := (x, Linear.term i)
    for _ in [0:maxLines + 1] do
      let mut first : Option (Nat × Int × Linear × Linear) := none
      for (t, k) in x.terms do
        if let some (time, y, z) := solved[(w, t)]? then
          if first.all (time < ·.1) then first := some (time, k, y, z)
      let some (_, k, y, z) := first | break
      x := (x.sub (y.scale k)).wrap w
      from_ := (from_.sub (z.scale k)).wrap w
    return (x, from_)
  let cover (i w : Nat) (d : Bool) (from_ : Linear) : Cover × Axiom :=
    let others := (from_.sub (.term i)).terms.map fun (j, k) => (j, -k)
    ((i, .bool d) :: others.map fun (j, _) => (j, .bool false), .combine w i others)
  for (i, w, x) in lines do
    let (y, from_) := reduce solved i w x
    if y.terms.isEmpty then
      if y.const % (2 ^ w : Nat) != 0 then return some (cover i w false from_)
    else if let some (t, k) := y.terms.find? (·.2 % 2 != 0) then
      let k : Int := inverse w (k % (2 ^ w : Nat)).toNat
      solved := solved.insert (w, t) (solved.size, (y.scale k).wrap w, (from_.scale k).wrap w)
  for (i, w, x) in goals do
    let (y, from_) := reduce solved i w x
    if y.terms.isEmpty && y.const % (2 ^ w : Nat) == 0 then return some (cover i w true from_)
  return none

/-- The most positions for one term. -/
def maxPositions : Nat := 24

/-- The most nodes that stand for bits if no term is shifted by another. Then there is also a
number for each position, so this is only for what a few positions show. -/
def maxPlainBits : Nat := 300

/-- The most false equations to find a position for. If a term is none of many numbers, then its
value says more than a position for each of these. -/
def maxDifferent : Nat := 8

/-- What the bits at positions need in the cell: something to split on, or more terms. This is
for a cell in which it matters by how much something is shifted, and that is not known, and for
equations between bitwise terms that are false. -/
def positions (ctx : Context) (s : Search) : Option (Nat × Dom) × List Request := Id.run do
  let g := ctx.graph
  -- Whether a node is one of the problem or of an instance, and decides about it in the cell.
  let own (i : Nat) : Bool :=
    !g.synthetic.contains i && if ctx.justify then s.relevant[i]! else i < ctx.added
  let matter (i : Nat) : Bool := own i || (g.overlaps[i]?).any own
  let truth (t : Nat) : Option Bool := s.doms[t]!.point?.map (· != 0)
  let shifts := g.uses.shifts.filter fun i =>
    matter i &&
      ((g.nodes[i]!.args[1]?).all fun o => s.doms[o]!.point?.isNone)
  if shifts.isEmpty && g.bits.size > maxPlainBits then return (none, [])
  let isWord (t : Nat) : Bool := g.sorts[t]! matches some (.word _)
  -- What only puts different bits together is a sum instead.
  let bitwise (t : Nat) : Bool := g.linears[t]! == .term t && g.nodes[t]!.op matches
    .wordBinary .and _ | .wordBinary .or _ | .wordBinary .xor _
  -- Positions to start from.
  let mut requests : List Request := []
  for i in g.uses.shifts do
    if !matter i then continue
    if let ⟨op, [u, o]⟩ := g.nodes[i]! then
      if s.doms[o]!.point?.isSome then continue
      let u := if op matches .wordBinary .lshr _ then u else i
      unless g.asked.contains (i, o) do requests := .bit i u o :: requests
      if u == i then
        for t in g.uses.ruled[i]! do
          if bitwise t then
            if matter t && !g.asked.contains (t, o) then
              requests := .bit t t o :: requests
  let mut equations : Array Nat := #[]
  let mut different := 0
  for i in ctx.words do
    if let ⟨.eq, [a, _]⟩ := g.nodes[i]! then
      if isWord a && matter i then
        match truth i with
        | some false =>
          if !shifts.isEmpty || g.nodes[i]!.args.any bitwise then
            different := different + 1
            unless g.asked.contains (i, i) do requests := .witness i :: requests
        | some true => equations := equations.push i
        | none => pure ()
  if different > maxDifferent then return (none, [])
  -- The terms that depend on a shift by a term.
  let mut symbolic : Std.HashSet Nat := {}
  let mut todo := shifts.toList
  while !todo.isEmpty do
    let t := todo.headD 0
    todo := todo.tail
    if symbolic.contains t then continue
    symbolic := symbolic.insert t
    for i in g.uses.ruled[t]! do
      if matter i then
        if isWord i then todo := i :: todo
        else if equations.contains i then todo := g.nodes[i]!.args ++ todo
  for i in ctx.words do
    if let ⟨.wordLt, args⟩ := g.nodes[i]! then
      if args.any symbolic.contains && matter i &&
          !g.asked.contains (i, i) && (truth i).isSome then
        requests := .order i :: requests
  unless requests.isEmpty do return (none, requests)
  -- The bits that matter.
  let mut seen : Std.HashSet Nat := {}
  let mut active : Array Nat := #[]
  let mut stack := (g.roots.toList.filter fun (i, _) => matter i).map (·.2)
  let mut fuel := 4 * Graph.maxBits
  while !stack.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let n := stack.headD 0
    stack := stack.tail
    if seen.contains n then continue
    seen := seen.insert n
    let some b := g.bits[n]? | continue
    active := active.push n
    for t in b.tests do
      if truth t == none then
        let value : Bool := match g.nodes[t]! with
          | ⟨.wordLt, [x, y]⟩ => suggestion ctx.arithmetic s x < suggestion ctx.arithmetic s y
          | _ => g.overlaps.contains t || s.phase[t]!
        return (some (t, .bool value), [])
    if b.guard.all fun (t, v) => truth t == some v then stack := b.parts ++ stack
    stack := b.also ++ stack
    for (e, m) in g.same.getD n [] do
      if truth e == some true then stack := m :: stack
  -- Equations say the same of both sides.
  let mut sides : Std.HashMap Nat (List Nat) := {}
  for e in equations do
    for t in g.nodes[e]!.args do sides := sides.insert t (e :: sides.getD t [])
  for n in active do
    if let some b := g.bits[n]? then
      -- A number is part of too many terms.
      if g.linears[b.term]!.terms.isEmpty then continue
      for e in sides.getD b.term [] do
        let other := (g.nodes[e]!.args.find? (· != b.term)).getD b.term
        if !g.asked.contains (e, n) && (g.positions.getD other []).length < maxPositions then
          requests := .transfer e n :: requests
      -- Terms that are built from this one.
      for t in g.uses.ruled[b.term]! do
        let node := g.nodes[t]!
        let lifts := bitwise t || node.op matches .wordUnary .not _ | .wordUnary .neg _ ||
          node.args[0]? == some b.term &&
            node.op matches .wordBinary .urem _ | .wordBinary .shl _ | .wordBinary .lshr _
        if lifts && (matter t || (g.compared[t]?).any matter) && !g.asked.contains (t, n) &&
            (g.positions.getD t []).length < maxPositions then
          requests := .lift t n :: requests
  unless requests.isEmpty do return (none, requests)
  let bit (n : Nat) : Option Bool :=
    let b := s.doms[n]!.bits
    if b.ones % 2 == 1 then some true else if b.zeros % 2 == 1 then some false else none
  for n in active do
    if (bit n).isNone && s.doms[n]!.point?.isNone then return (some (n, .num .top ⟨0, 1⟩), [])
  -- One position has one bit.
  let mut leaves : Std.HashMap (Nat × Int) (List Nat) := {}
  for n in active do
    let some b := g.bits[n]? | continue
    unless b.parts.isEmpty do continue
    let v := (s.doms[b.position]!.point?).getD (suggestion ctx.arithmetic s b.position).floor
    let others := leaves.getD (b.term, v) []
    for m in others do
      if bit m != bit n then
        let some c := g.bits[m]? | continue
        if c.position == b.position then continue
        let e := g.index[(⟨.eq, [c.position, b.position]⟩ : Node)]? <|>
          g.index[(⟨.eq, [b.position, c.position]⟩ : Node)]?
        match e with
        | none => return (none, [.collide n m])
        | some e =>
          if !g.asked.contains (n, m) && !g.asked.contains (m, n) then return (none, [.collide n m])
          if truth e == none then return (some (e, .bool true), [])
          for (j, k) in [(c.position, b.position), (b.position, c.position)] do
            let t : Node := ⟨.wordLt, [j, k]⟩
            if let some t := g.index[t]? then
              if truth t == none then return (some (t, .bool true), [])
    leaves := leaves.insert (b.term, v) (n :: others)
  return (none, [])

/-- Restarts come after 100 times these numbers of conflicts. -/
partial def luby (i : Nat) : Nat :=
  let rec size (k : Nat) : Nat := if 2 ^ k - 1 ≥ i then k else size (k + 1)
  let k := size 1
  if i == 2 ^ k - 1 then 2 ^ (k - 1) else luby (i - (2 ^ (k - 1) - 1))

/-- The most instances to add in one round. -/
def maxInstances : Nat := 100

/-- After this many models, look at instances for the terms that there are once more. Models alone
may never come to an end. -/
def maxModels : Nat := 48

/-- The most instances to add then. -/
def maxPassed : Nat := 10

/-- Without patterns, almost every choice of terms says something new. It is enough to find this
many. -/
def maxFound : Nat := 1000

/-- Where to look for instances. -/
inductive Scope where
  /-- Match the patterns with terms that matter in the cell. -/
  | relevant
  /-- Match the patterns with all terms. -/
  | ground
  /-- Take all terms that matter, whatever the patterns say. -/
  | sorts
deriving BEq

/-- Instances that say something new in the cell. Returns whether some have to wait. -/
def findInstances (scope : Scope) : SearchM (List Request × Bool) := do
  let ctx ← read
  let s ← get
  let g := ctx.graph
  let marked := s.marks.map (·.2)
  let quantifiers := marked.filter (g.nodes[·]!.op matches .forall ..)
  let requests := quantifiers.foldl (init := []) fun requests q =>
    if s.doms[q]!.itv.isFalse && (g.instances.getD q #[]).all (!·.witness) then
      .refute q :: requests
    else requests
  if !requests.isEmpty then return (requests, false)
  let byHead := if scope != .ground then s.byHead else
    g.ground.foldl (init := Array.replicate g.nodes.size #[]) fun byHead i =>
      byHead.modify g.head[i]! (·.push i)
  let v := View.ofCell g s.doms s.classes marked byHead
  let mut found : Array Match := #[]
  -- Other scopes have other relations.
  let mut matching ← if scope != .relevant then pure { round := 1 } else modifyGet fun s =>
    ({ s.matching with steps := 0, round := s.matching.round + 1 }, { s with matching := {} })
  for q in quantifiers do
    if scope == .sorts && found.size ≥ maxFound then break
    if s.doms[q]!.itv.isFalse then continue
    let (new, m) := (matches_ v (scope != .sorts) q).run matching
    matching := m
    found := found ++ new
  let work := g.nodes.size + matching.steps
  modify fun s => { s with work := s.work + work }
  if scope == .relevant then modify fun s => { s with matching }
  let early := found.filter (·.generation < s.generation)
  let refuting := early.filter (·.refutes)
  let chosen := if refuting.isEmpty then early else refuting
  let chosen := chosen.toList.mergeSort fun a b => a.generation ≤ b.generation
  return ((chosen.take maxInstances).map .instance, early.size < found.size)

partial def loop (limit : Nat) (restarts nextRestart : Nat) : SearchM Outcome := do
  saturate
  if (← get).work > limit then return .done (.unknown "step limit reached")
  if (← get).conflict.isNone then checkLinear
  if let some conflict := (← get).conflict then
    if ← learn conflict then return .done .unsat
    loop limit restarts nextRestart
  else if (← get).conflicts ≥ nextRestart then
    backtrack 0
    loop limit (restarts + 1) ((← get).conflicts + 100 * luby (restarts + 1))
  else if ← follow then
    -- This comes before the next split, so that going back does not lose what follows.
    loop limit restarts nextRestart
  else if let some (t, first) ← nextSplit then
    guess t (.bool first)
    loop limit restarts nextRestart
  else if ← followCovers then loop limit restarts nextRestart
  else
    let ctx ← read
    let a := ctx.arithmetic
    -- Every Boolean that matters has a value.
    checkCuts
    if (← get).conflict.isNone then checkCircles
    if let some conflict := (← get).conflict then
      if ← learn conflict then return .done .unsat
      return ← loop limit restarts nextRestart
    let s ← get
    if let some (c, a) := combine ctx s then
      modify fun s => Id.run do
        let batch := { level := s.levels.size, covers := #[s.covers.size] }
        let s := (s.addAxiom c a).look ctx batch
        return if s.levels.isEmpty then s else { s with batches := s.batches.push batch }
      return ← loop limit restarts nextRestart
    if let some (t, d) := undecidedDivisor ctx s then
      guess t d
      return ← loop limit restarts nextRestart
    unless ctx.grows do
      -- The candidate has the values of the simplex if those are integers. To see that they make
      -- terms equal that have to differ, it is not needed.
      if ctx.linear && (fractional a s).isNone then
        if let some t := separate ctx s then
          guess t (.bool s.phase[t]!)
          return ← loop limit restarts nextRestart
      for suggest in if ctx.linear then [true] else [true, false] do
        let m := candidate ctx.problem a s suggest
        modify fun s => { s with work := s.work + ctx.problem.nodes.size }
        if ctx.problem.holds m then return .done (.candidate m)
    if ctx.rich then
      if let some t := separate ctx s true then
        guess t (.bool s.phase[t]!)
        return ← loop limit restarts nextRestart
      let (split, bits) := positions ctx s
      if let some (t, d) := split then
        guess t d
        return ← loop limit restarts nextRestart
      unless bits.isEmpty do return .grow bits
    if ctx.grows then
      -- With products, the numbers can grow so much that splitting on fractions does not end.
      if (ctx.linear || s.fractions < maxFractions) && (fractional a s).isSome then
        modify fun s => { s with fractions := s.fractions + 1 }
        checkRows
        if let some conflict := (← get).conflict then
          if ← learn conflict then return .done .unsat
          return ← loop limit restarts nextRestart
        if let some (t, x) := fractionalSum ctx (← get) then
          trySum t (integral x)
          return ← loop limit restarts nextRestart
        if let some (t, x) := fractional a (← get) then
          guess t (integral x)
          return ← loop limit restarts nextRestart
        -- What follows needs the state from before.
        return ← loop limit restarts nextRestart
      modify fun s => { s with fractions := s.fractions - 1 }
      if let some t := separate ctx s then
        guess t (.bool s.phase[t]!)
        return ← loop limit restarts nextRestart
      if let some (t, d) := mismatchedWord ctx s then
        modify fun s => { s with work := s.work + ctx.words.size }
        guess t d
        return ← loop limit restarts nextRestart
      let elements := missingElements ctx s
      unless elements.isEmpty do return .grow elements
      if let some q := undecidedElement ctx s then
        guess q (.bool true)
        return ← loop limit restarts nextRestart
      let (split, unfolds) := incomplete ctx s
      if let some (t, d) := split then
        guess t d
        return ← loop limit restarts nextRestart
      let mut words := {}
      unless ctx.graph.defined.isEmpty do
        modify fun s => { s with work := s.work + ctx.graph.nodes.size }
        match (textView ctx s).solve with
        | .needs (.split t d :: _) =>
          guess t d
          return ← loop limit restarts nextRestart
        | .needs [] => return .done (.unknown "strings that differ in the cell")
        | .needs needs => return .grow (needs.map .text)
        | .words all => words := all
        | .unknown why => return .done (.unknown why)
      let (undecided, pairs) := shared ctx s
      modify fun s => { s with work := s.work + ctx.graph.nodes.size }
      -- Assume that the numbers are equal. If that is refuted, the simplex has to move.
      if let some (e, place) := undecided then
        modify fun s => { s with compared := place }
        guess e (.bool true)
        return ← loop limit restarts nextRestart
      -- The first sums that the search splits on come before new products.
      match if s.tried.size < maxFirst then wrongMultiple ctx s else none with
      | some (.inl (t, d)) =>
        if !s.tried.contains t then
          trySum t d
          return ← loop limit restarts nextRestart
      | some (.inr request) => return .grow [request]
      | none => pure ()
      -- An equation of the problem can be false in the cell without being looked at.
      let missing (a b : Nat) : Bool := (ctx.graph.equation a b).all (!matters ctx s ·)
      let mut requests := pairs.filterMap fun (a, b) =>
        if missing a b then some (.equation a b) else none
      requests := unfolds ++ knownDivisions ctx s ++ (missingProducts ctx s).map (fun (a, b) => .product a b) ++ requests
      let mut (instances, waiting) := ([], false)
      if ctx.justify then (instances, waiting) ← findInstances .relevant
      if requests.isEmpty && instances.isEmpty then
        requests := (missingProducts ctx s true).map fun (a, b) => .product a b
      if ctx.justify then
        -- Look further when there is nothing more to find.
        if requests.isEmpty && instances.isEmpty then
          match wrongValue ctx s (wrongMultiple ctx s) with
          | some (.inl (t, d)) =>
            trySum t d
            return ← loop limit restarts nextRestart
          | some (.inr request) => return .grow [request]
          | none => pure ()
        if requests.isEmpty && instances.isEmpty && !waiting then
          (instances, waiting) ← findInstances .ground
        requests := requests ++ instances
        if requests.isEmpty && waiting then
          modify fun s => { s with generation := s.generation + 1 }
          -- The cell says little if so many instances hold in it, so choose again.
          backtrack 0
          return ← loop limit restarts nextRestart
      unless requests.isEmpty do return .grow requests
      let passed := ctx.justify && !s.examined && s.models % maxModels == maxModels - 1
      if !s.examined && !passed then
        let b := { sketch ctx s with texts := words }.build
        modify fun s => { s with work := s.work + ctx.graph.nodes.size }
        let holds := ctx.problem.asserts.all fun a => b.values[a]! == some (.bool true)
        -- The assertions do not say what the instances of a quantifier are.
        if ctx.justify then
          if holds && b.wrong.isEmpty then return .examine b
        else if holds then return .done (.candidate (b.model ctx.graph))
        modify fun s => { s with forProduct := !s.forProduct }
        if s.forProduct then
          match wrongValue ctx s (wrongMultiple ctx s) with
          | some (.inl (t, d)) =>
            trySum t d
            return ← loop limit restarts nextRestart
          | some (.inr request) => return .grow [request]
          | none => pure ()
        if let some split := repair ctx s b then
          match split with
          | .inl (t, d) =>
            guess t d
            return ← loop limit restarts nextRestart
          | .inr request => return .grow [request]
      if ctx.justify then
        modify fun s => { s with models := s.models + 1 }
        let (others, later) ← findInstances .sorts
        let others := if passed then others.take maxPassed else others
        unless others.isEmpty do return .grow others
        if later then
          modify fun s => { s with generation := s.generation + 1 }
          backtrack 0
          return ← loop limit restarts nextRestart
        if passed then return ← loop limit restarts nextRestart
    else
      if ctx.linear then
        if (fractional a s).isSome then
          checkRows
          if let some conflict := (← get).conflict then
            if ← learn conflict then return .done .unsat
            return ← loop limit restarts nextRestart
          if let some (t, x) := fractional a (← get) then
            guess t (integral x)
            return ← loop limit restarts nextRestart
          -- What follows needs the state from before.
          return ← loop limit restarts nextRestart
      if let some t := violated ctx s then
        guess t (.bool s.phase[t]!)
        return ← loop limit restarts nextRestart
    modify fun s => { s with forProduct := !s.forProduct }
    match wrongValue ctx s (if s.forProduct then wrongMultiple ctx s else none) with
    | some (.inl (t, d)) =>
      trySum t d
      return ← loop limit restarts nextRestart
    | some (.inr request) => return .grow [request]
    | none => pure ()
    -- Give the numbers values, from the smallest range up.
    let mut best : Option (Nat × Option Nat) := none
    for t in ctx.numbers do
      match (s.doms.getD t .any).itv with
      | ⟨some l, some h⟩ =>
        let width := (h - l).toNat
        if width > 0 && (best.all fun (_, w) => w.all (width < ·)) then best := some (t, some width)
      | _ => if best.isNone then best := some (t, none)
    match best with
    | none =>
      match mismatch ctx s with
      | none =>
        if ← follow then loop limit restarts nextRestart
        else return .done (.unknown "a cell that cannot be split")
      | some (t, d) =>
        guess t d
        loop limit restarts nextRestart
    | some (t, _) =>
      let I := (s.doms.getD t .any).itv
      let v := closest 0 I
      guess t (.num (if I.hi == some v then .atLeast v else .atMost v))
      loop limit restarts nextRestart

/-! ## Rounds -/

/-- The most cuts to keep in the next round. With more, the simplex starts again without any. -/
def maxKeptCuts : Nat := 1000

/-- Go on in a graph with new nodes, those from `start` on, in the cell where the search is. `new`
has covers that are new, `comparisons` are those of `Context.comparisons` that are, and `added`
are new nodes that matter if others do. -/
def Search.extend (s : Search) (ctx : Context) (g : Graph) (start : Nat)
    (new : Array (Cover × Axiom)) (comparisons : Array (Nat × Nat × Nat)) (added : Array Wanted) :
    Context × Search := Id.run do
  let n := g.nodes.size
  let nodes := g.groundFrom start
  let problem := { ctx.problem with nodes := g.nodes }
  let (equations, joined) := ctx.equations.extend g
  let u := g.uses
  -- Next to strings, bit-vectors have auxiliary terms, but no value is tried for them alone.
  let justify := ctx.justify || (!g.defined.isEmpty && !u.words.isEmpty) ||
    (Array.range' start (n - start)).any (g.nodes[·]!.op matches .forall ..)
  let mut ctx := { ctx with
    graph := g, problem, sorts := g.sorts, linears := g.linears, equations
    comparisons := ctx.comparisons ++ comparisons
    structural := u.structural, divisions := u.divisions, words := u.words, users := u.ruled
    numbers := u.constants, linear := u.linear
    enumerated := ctx.enumerated ++ nodes.filter fun i => match g.sorts[i]! with
      | some (.datatype d) => (List.range d.size).all fun c => d.fields c == some []
      | _ => false
    greatest := 2 ^ 64 * g.greatest
    justify
    grows := ctx.grows &&
      (equations.enabled || justify || !g.powers.isEmpty || !g.defined.isEmpty) }
  let grow {α : Type} (a : Array α) (x : α) : Array α := a ++ Array.replicate (n - start) x
  let fresh := (Array.range' start (n - start)).map fun i => domOfSort g.sorts[i]!
  let mut s := s
  let heap := s.heap
  s := { s with heap := .ofSize 0 }
  let splits := if ctx.justify then #[]
    else nodes.filter fun t => t < ctx.added && g.sorts[t]! == some .bool
  s := { s with
    doms := if start == 0 then (initial problem).doms else s.doms ++ fresh
    root := if start == 0 then (initial problem).doms else s.root ++ fresh
    last := grow s.last 0, watches := grow s.watches #[], waiting := grow s.waiting false
    changes := grow s.changes 0, phase := grow s.phase false
    relevant := grow s.relevant false, followed := false, examined := s.examined && start == n
    byHead := grow s.byHead #[]
    heap := splits.foldr (fun t h => h.insert t) (heap.extend (n - start))
    added := s.added ++ added }
  -- The rules for open nodes say nothing, nor do those for nodes with values.
  for i in [start:n] do
    if g.isOpen i || (g.value i).isSome then s := { s with waiting := s.waiting.set! i true }
  let covers := Array.range' s.covers.size new.size
  for (c, a) in new do s := s.addAxiom c a
  -- The classes start when there is a function.
  let mut terms := #[]
  if equations.enabled then
    let classes := s.classes
    let first := classes.root.size
    s := { s with classes := {} }
    s := { s with classes := classes.extend g }
    let mut seen : Std.HashSet Nat := {}
    let all := (g.groundFrom first).toList.flatMap (Classes.toMeet g) ++
      joined.toList.flatMap (Classes.toMeetMember g)
    for i in all do
      unless seen.contains i do
        seen := seen.insert i
        terms := terms.push i
  -- Take the arithmetic apart, so that it is updated in place.
  let (bounds, arithmetic) := (s.bounds, ctx.arithmetic)
  s := { s with bounds := {} }
  ctx := { ctx with arithmetic := {} }
  let again := s.levels.isEmpty && bounds.cuts.size > maxKeptCuts
  let (arithmetic, bounds, causes) :=
    if again then
      let (a, b, causes) := Bounds.extend {} {} g problem 0 equations.numbers
      (a, { b with seen := s.trail.size }, causes)
    else bounds.extend arithmetic g problem start
      (joined.filter (g.sorts[·]! matches some .int | some .real | some (.word _)))
  s := { s with bounds }
  ctx := { ctx with arithmetic }
  let batch := { level := s.levels.size, nodes, covers, terms, bounds := causes }
  s := s.look ctx batch
  unless s.levels.isEmpty do s := { s with batches := s.batches.push batch }
  return (ctx, s)

/-- Add what was asked for. Returns the covers for it. -/
def addRequests (requests : List Request) : GraphM (Array (Cover × Axiom)) := do
  let mut covers := #[]
  let add (i : Instance) (witness : Bool) : GraphM Cover := do
    modify fun g => { g with
      instances := g.instances.alter i.quantifier fun is =>
        some ((is.getD #[]).push { terms := i.terms, result := i.result, witness }) }
    return [(i.quantifier, .bool witness), (i.result, .bool !witness)]
  for r in requests do
    match r with
    | .instance m =>
      modify ({ · with current := m.generation + 1 })
      let sorts := ((← get).variables m.quantifier).1.map (·.2)
      let terms ← (m.terms.zip sorts).mapM fun (t, s) => match t with
        | some t => pure t
        | none => Graph.anyOf s
      let i ← Graph.instantiate m.quantifier terms
      let c ← add i false
      covers := covers.push (c, .instance i)
    | .counter c q vars exact chosen =>
      modify ({ · with current := c.graph.generation[q]! + 1 })
      if let some terms ← c.terms vars exact chosen then
        let i ← Graph.instantiate q terms
        covers := covers.push (← add i false, .instance i)
    | .refute q =>
      let generation := (← get).generation[q]!
      modify ({ · with current := generation })
      for i in (← Graph.refute q) do
        let c ← add i true
        covers := covers.push (c, .instance i)
    | .text need => match need with
      | .split .. => pure ()
      | .say a => Graph.say a
      | .expand i length => Graph.expand i length
      | .define i => Graph.define i
      | .occurrence r j => Graph.addOccurrence r j
      | .differ e => Graph.addTextDifference e
      | .character t k => Graph.addCharacter t k
      | .equation a b =>
        let i ← Graph.addEquation a b
        Graph.define i
        modify fun g => { g with shared := g.shared.insert i }
    | .equation a b =>
      let i ← match (← get).index[(⟨.eq, [b, a]⟩ : Node)]? with
        | some i => pure i
        | none => Graph.add ⟨.eq, [a, b]⟩
      modify fun g => { g with shared := g.shared.insert i }
    | .unfold x c =>
      let g ← get
      modify ({ · with current := g.generation[x]! })
      if let some (.datatype d) := g.sorts[x]! then Graph.unfold d c x
    | .written w =>
      let g ← get
      modify ({ · with current := g.generation[w]!, asked := g.asked.insert (w, w) })
      covers := covers ++ (← Graph.addWritten w)
    | .kept w j r =>
      let g ← get
      modify ({ · with current := max g.generation[w]! g.generation[j]! })
      covers := covers ++ (← Graph.addKept w j r)
    | .known t r =>
      let g ← get
      modify ({ · with current := max g.generation[t]! g.generation[r]! })
      Graph.addKnown t r
    | .difference e =>
      let g ← get
      modify ({ · with current := g.generation[e]!, asked := g.asked.insert (e, e) })
      covers := covers ++ (← Graph.addDifference e)
    | .product a b =>
      let g ← get
      modify ({ · with current := max g.generation[a]! g.generation[b]! })
      let _ ← Graph.add ⟨.mul, [a, b]⟩
    | .factor b m =>
      let g ← get
      modify ({ · with current := m.foldl (fun n t => max n g.generation[t]!) g.generation[b]! })
      let _ ← Graph.add ⟨.mul, [b, ← Graph.addMonomial m]⟩
    | .sum x =>
      let g ← get
      modify ({ · with current := x.terms.foldl (fun n (t, _) => max n g.generation[t]!) 0 })
      let i ← Graph.addLinear x
      unless g.splits.contains i do modify fun g => { g with splits := g.splits.push i }
    | .divide i k =>
      let g ← get
      modify ({ · with current := g.generation[i]! })
      if let ⟨op, [a, _]⟩ := g.nodes[i]! then
        let _ ← Graph.add ⟨op, [a, ← Graph.add ⟨.int k, []⟩]⟩
    | .witness e =>
      let g ← get
      modify ({ · with current := g.generation[e]!, asked := g.asked.insert (e, e) })
      if let ⟨.eq, [a, b]⟩ := g.nodes[e]! then
        if let some (.word w) := g.sorts[a]! then
          let z ← Graph.add ⟨.wordBinary .xor w, [a, b]⟩
          let c ← Graph.lowestOf w z
          Graph.root e (← Graph.bitOf w z c)
    | .order i =>
      let g ← get
      modify ({ · with current := g.generation[i]!, asked := g.asked.insert (i, i) })
      if let ⟨.wordLt, [a, b]⟩ := g.nodes[i]! then
        if let some (.word w) := g.sorts[a]! then
          let z ← Graph.add ⟨.wordBinary .xor w, [a, b]⟩
          let c ← Graph.highestOf w z
          Graph.root i (← Graph.bitOf w z c)
          let n ← Graph.bitOf w a c
          let m ← Graph.bitOf w b c
          modify fun g => { g with
            pending := g.pending.push (.position (.order i n m)), compared := g.compared.insert z i }
    | .bit i u j =>
      let g ← get
      modify ({ · with current := g.generation[i]!, asked := g.asked.insert (i, j) })
      if let some (.word w) := g.sorts[u]! then Graph.root i (← Graph.bitOf w u j)
    | .lift t n =>
      let g ← get
      modify ({ · with current := g.generation[t]!, asked := g.asked.insert (t, n) })
      if let (some (.word w), some bit) := (g.sorts[t]!, g.bits[n]?) then
        let j ← match g.nodes[t]! with
          | ⟨.wordBinary .shl _, [_, o]⟩ => Graph.shift w bit.position o true
          | ⟨.wordBinary .lshr _, [_, o]⟩ => Graph.shift w bit.position o false
          | _ => pure bit.position
        Graph.root t (← Graph.bitOf w t j)
    | .transfer e n =>
      let g ← get
      modify ({ · with current := g.generation[e]!, asked := g.asked.insert (e, n) })
      if let (⟨.eq, [a, b]⟩, some bit) := (g.nodes[e]!, g.bits[n]?) then
        if let some (.word w) := g.sorts[a]! then
          let m ← Graph.bitOf w (if a == bit.term then b else a) bit.position
          Graph.agree n m e
    | .collide n m =>
      let g ← get
      modify ({ · with asked := g.asked.insert (n, m) })
      if let (some x, some y) := (g.bits[n]?, g.bits[m]?) then
        let node : Node := ⟨.eq, [x.position, y.position]⟩
        let isNew := !(← get).index.contains node
        let e ← Graph.add node
        if isNew then modify fun g => { g with synthetic := g.synthetic.insert e }
        Graph.agree n m e
  return covers

/-- How a search ends. -/
inductive Verdict where
  | refuted
  /-- These values of the terms meet all that the search is about. -/
  | found (b : Build)
  /-- The assertions hold in this model. The certificate is there if it takes one. -/
  | model (m : Model) (c : Option Certificate)
  | unknown (reason : String)
deriving Inhabited

/-- Add the node that says that some of these nodes are false. -/
def deny : List Nat → GraphM Nat
  | [] => Graph.add ⟨.bool false, []⟩
  | a :: rest => do
    let r ← deny rest
    Graph.add ⟨.or, [← Graph.add ⟨.not, [a]⟩, r]⟩

/-- The terms that show that a quantifier is false, for its variables, if there are any. -/
partial def witnessesOf (g : Graph) (q : Nat) : List Nat :=
  match (g.instances.getD q #[]).find? (·.witness) with
  | some made => made.terms ++ witnessesOf g made.result
  | none => []

/-- The most quantifiers to find counterexamples for at one time. -/
def maxCounters : Nat := 10

/-- How deep searches for counterexamples may be nested. -/
def maxDepth : Nat := 12

mutual

/-- Search in larger and larger graphs. The nodes from `start` on and the covers `new` have
not been looked at. If terms may be added, there are also some for axioms. -/
partial def rounds (p : Problem) (limit : Nat) (g : Graph) (start : Nat)
    (new : Array (Cover × Axiom)) (ctx : Context) (s : Search) (rich : Bool) (depth : Nat := 0) :
    Verdict × Graph × Search :=
  let g := if rich then ((Graph.addTerms start).run g).2 else g
  let g := (Array.range' start (g.nodes.size - start)).foldl (init := g) fun g i =>
    if g.nodes[i]!.op matches .forall .. && !g.isOpen i then
      let patterns := (g.patterns[i]?).getD (g.choosePatterns i)
      { g with
        patterns := g.patterns.insertIfNew i patterns
        plans := g.plans.insert i (patterns.map (g.plan i)) }
    else g
  let axioms := g.axioms { p with nodes := g.nodes } start
  let g := { g with pending := #[], stated := g.clauses.size }
  let comparisons := axioms.filterMap fun
    | (_, .default ..) | (_, .elsewhere ..) | (_, .text ..) => none
    | ([(i, _), (j, _), (k, _)], _) => some (i, j, k)
    | _ => none
  let added := new.filterMap fun
    | ((q, d) :: _, .instance i) =>
      some { because := q, node := i.result, exception := some (d == .bool true) }
    | _ => none
  let added := added ++ g.wanted
  let g := { g with wanted := #[] }
  let (ctx, s) := s.extend ctx g start (new ++ axioms) comparisons added
  let conflicts := s.conflicts
  let run : SearchM Outcome := do
    let outcome ← loop limit 1 (conflicts + 100)
    if (← get).bounds.cuts.size > maxKeptCuts then backtrack 0
    return outcome
  let next (requests : List Request) (g : Graph) (ctx : Context) (s : Search) :
      Verdict × Graph × Search :=
    -- Forget the graph in the context, so that it is updated in place.
    let ctx := { ctx with
      graph := {}, problem := { p with nodes := #[] }, sorts := #[], linears := #[], users := #[]
      equations := { numbers := ctx.equations.numbers, joined := ctx.equations.joined }
      structural := #[], divisions := #[], words := #[], numbers := #[] }
    let start := g.nodes.size
    let (new, g) := (addRequests requests).run g
    if requests.any (· matches .text _) && new.isEmpty && g.nodes.size == start &&
        g.clauses.size == g.stated && g.pending.isEmpty then
      (.unknown "nothing more to say about strings", g, s)
    else rounds p limit g start new ctx { s with work := s.work + g.nodes.size } rich depth
  match (run.run ctx).run s with
  | (.done .unsat, s) => (.refuted, g, s)
  | (.done (.sat m), s) | (.done (.candidate m), s) => (.model m none, g, s)
  | (.done (.unknown r), s) => (.unknown r, g, s)
  | (.grow requests, s) => next requests g ctx s
  | (.examine b, s) =>
    let m := g.model.getD (b.model g true)
    let (answer, work) := counterexamples (limit - s.work) g s m b depth
    let s := { s with work := s.work + work, models := s.models + 1 }
    match answer with
    | some [] =>
      if g.model.isSome then (.found b, g, s)
      else
        let (c, work) := certify p (limit - s.work) g s m b
        let s := { s with work := s.work + work }
        match c with
        | some c => (.model m c, g, s)
        | none => next [] g ctx { s with examined := true }
    | some requests => next requests g ctx s
    | none => next [] g ctx { s with examined := true }

/-- Look for values for which a quantifier that is true in the cell is false in the model, and
return instances that rule out the model. There are none if all quantifiers hold, and `none` means
that this did not find out. Also returns the work that was done. -/
partial def counterexamples (limit : Nat) (g : Graph) (s : Search) (m : Model) (b : Build)
    (depth : Nat) : Option (List Request) × Nat := Id.run do
  let mut active := (s.marks.map (·.2)).toList.filter fun q =>
    g.nodes[q]!.op matches .forall .. && s.doms[q]!.itv.isTrue
  if active.isEmpty then return (some [], 0)
  if depth ≥ maxDepth then return (none, 0)
  let given := g.given m b.values
  let mut requests := []
  let mut work := 0
  for _ in [0:maxCounters] do
    let (root, h) := (deny active).run given
    let p : Problem := { asserts := #[root] }
    work := work + h.nodes.size
    let ctx : Context := { problem := p, added := h.nodes.size, rich := true }
    let (verdict, h, t) := rounds p (limit - work) h 0 #[] ctx {} true (depth + 1)
    work := work + t.work
    match verdict with
    | .refuted => return (some requests, work)
    | .found b' =>
      let c : Counter := {
        graph := h, doms := t.doms, marks := t.marks.map (·.2), values := b'.values
        size := g.nodes.size }
      let failed := active.filter fun q => t.relevant[q]! && t.doms[q]!.itv.isFalse
      if failed.isEmpty then return (none, work)
      for q in failed do
        let vars := witnessesOf h q
        let chosen := c.improve q (vars.map fun v => (v, b'.values[v]!)) (s.marks.map (·.2)).toList
        -- Those terms that say most, if the instance is false in the model.
        let choose (exact : Bool) : Option Request := do
          let (terms, g') := (c.terms vars exact chosen).run given
          let terms ← terms
          let (i, g') := (Graph.instantiate q terms).run g'
          if g'.value i.result == some (.bool true) then none else some (.counter c q vars exact chosen)
        let some r := choose false <|> choose true | return (none, work)
        requests := r :: requests
      active := active.filter (!failed.contains ·)
      if active.isEmpty then return (some requests, work)
    | _ => return (if requests.isEmpty then none else some requests, work)
  return (some requests, work)

/-- Show that the assertions hold in a model, given that no counterexample was found. -/
partial def certify (p : Problem) (limit : Nat) (g : Graph) (s : Search) (m : Model) (b : Build) :
    Option Certificate × Nat := Id.run do
  let start : Graph := { p.nodes.foldl Graph.push { model := some m } with
    patterns := p.patterns.foldr (init := {}) fun (q, ts) m => m.insert q (ts :: m.getD q []) }
  let open_ := p.asserts.toList.filter fun a => start.value a != some (.bool true)
  let (root, start) := (deny open_).run start
  -- The values that show that a quantifier is false.
  let mut requests : List Request := []
  let mut h := start
  for (_, q) in s.marks do
    if q < p.nodes.size && g.nodes[q]!.op matches .forall .. && s.doms[q]!.itv.isFalse then
      let vars := witnessesOf g q
      let (terms, h') := (vars.mapM fun v => match valueOrAny b b.supply g v with
        | some v => Graph.nodeOf v
        | none => pure none).run h
      h := h'
      if let some terms := terms.mapM id then
        if terms.length == (h.variables q).1.length then
          requests := .instance {
            quantifier := q, terms := terms.map some, generation := 0, refutes := false } :: requests
  let q : Problem := { asserts := #[root] }
  let (new, all) := (addRequests requests).run h
  let ctx : Context := { problem := q, added := all.nodes.size, rich := true }
  let (verdict, last, t) := rounds q limit all 0 new ctx {} true 1
  let c : Certificate := {
    nodes := last.nodes.extract p.nodes.size, index := last.index, open_, root, steps := t.steps }
  match verdict with
  | .refuted => return (if c.check p m then some c else none, t.work)
  | _ => return (none, t.work)

end

/-- Search for a model or a refutation, and check a refutation. With `rich`, terms may be
added. -/
def attempt (p : Problem) (rich : Bool) (limit : Nat) (completes : Bool := false) : Claim :=
  if (initial p).empty then .unknown "an assertion that is not Boolean"
  else
    let ctx := { problem := { p with nodes := #[] }, added := p.nodes.size, rich }
    let (verdict, g, s) := rounds p limit { Graph.ofProblem p with completes } 0 #[] ctx {} rich
    match verdict with
    | .refuted =>
      let q := p.extend (g.nodes.extract p.nodes.size)
      if q.wellFormed && check q g.index s.steps then .unsat
      else .unknown "the refutation was rejected"
    | .model m none => .candidate m
    | .model m (some c) =>
      if c.check p m then .sat m else .unknown "the certificate was rejected"
    | .found _ => .unknown "a model that was not examined"
    | .unknown r => .unknown r

/-- The limit for the first attempt, for each node. -/
def firstLimit : Nat := 30

/-- The limits for the first attempts with products of real terms. -/
def firstProducts : Nat := 30000

/-- Try without added terms first, unless there are quantifiers or products of real terms. That is
enough for many problems, and in a large one the terms can cost more than the search.

With products of real terms, a few problems need all products of a low degree, and the others are
harder with them. So there is one short attempt with these. -/
def engine : Engine where
  name := "cover"
  first := 400000
  run p limits :=
    let isLiteral (a : Nat) : Bool := p.nodes[a]!.op matches .real _
    let isProduct (n : Node) : Bool := match n.op, n.args with
      | .realMul, args => !args.any isLiteral
      | .realDiv, [_, b] => !isLiteral b
      | _, _ => false
    if p.nodes.any isProduct then
      let short := min limits.steps firstProducts
      match attempt p true short with
      | .unknown _ => match attempt p true short (completes := true) with
        | .unknown _ => attempt p true limits.steps
        | result => result
      | result => result
    else if p.nodes.any fun n => n.op matches .forall .. then attempt p true limits.steps
    else match attempt p false (min limits.steps (firstLimit * p.nodes.size)) with
      | .unknown _ => attempt p true limits.steps
      | result => result

end Eremos.Cover
