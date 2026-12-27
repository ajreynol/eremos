import Eremos.Cover.Arithmetic
import Eremos.Cover.Classes
import Eremos.Cover.Core
import Eremos.Cover.Definitions
import Eremos.Cover.Explain
import Eremos.Cover.Game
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

/-- Facts that cannot all hold. -/
structure Conflict where
  facts : List (Nat × Dom)
  /-- The reason that shows it. -/
  hint : Option Reason := none

/-- What two integers or bit-vectors are. -/
inductive SidesShape where
  /-- Each is a variable of the simplex and a number. -/
  | variables
  /-- One is, and the other one is only a number. -/
  | number
  | other
deriving Inhabited

/-- An equation between two terms with values in the simplex, and what tells its sides apart. -/
structure Sides where
  equation : Nat
  /-- The nodes that say that the first side is at most the second one, and the other way around. -/
  less : Nat
  greater : Nat
  left : Nat
  right : Nat
  shape : SidesShape := .other
  /-- These variables, and how much more the first side adds. -/
  first : Nat := 0
  second : Nat := 0
  offset : Int := 0
deriving Inhabited

structure Context where
  graph : Graph := {}
  /-- The problem with the nodes of the graph. -/
  problem : Problem
  sorts : Array (Option Srt) := #[]
  /-- What the core uses of the graph. Nodes that have variables are not among the users. -/
  gates : Gates := {}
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
  /-- Those of numbers, and those of bit-vectors of which both are sums or fields. -/
  numberSides : Array Sides := #[]
  wordSides : Array Sides := #[]
  /-- For each integer that is a variable of the simplex and a number, one more than the variable, and `0` for
  other terms. -/
  places : Array Nat := #[]
  /-- The equations between terms of datatypes. -/
  structural : Array Nat := #[]
  /-- The terms of datatypes whose constructors have no fields. -/
  enumerated : Array Nat := #[]
  /-- The constants that are strings. -/
  textNames : Array Nat := #[]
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
  /-- Whether to look for points that meet the inequalities of a cell. A refutation needs none. -/
  seeksModels : Bool := true
  /-- Whether the search ends when it finds a point with roots of polynomials. -/
  seeksRoots : Bool := false

/-- Where to look for instances. -/
inductive Scope where
  /-- Match the patterns with terms that matter in the cell. -/
  | relevant
  /-- Match the patterns with all terms. -/
  | ground
  /-- Take all terms that matter, whatever the patterns say. -/
  | sorts
deriving BEq, Inhabited

/-- Terms to add. -/
inductive Request where
  | instance (m : Match) (scope : Scope)
  /-- Instances that show that a quantifier is false. -/
  | refute (q : Nat)
  /-- The instance for a counterexample, which gives the variables `vars` of `q` values. It has terms
  with exactly these if `exact`, and otherwise the terms that are chosen for some. -/
  | counter (c : Counter) (q : Nat) (vars : List Nat) (exact : Bool) (chosen : Std.HashMap Nat Nat)
  /-- What a strategy puts for the variables of `q`. -/
  | choice (q : Nat) (terms : List Game.Choice)
  /-- An equation to split on. -/
  | equation (a b : Nat)
  /-- The equations of which one is true, because the node `d` says that terms are not distinct. -/
  | coincidence (d : Nat)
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
  /-- Whether `j` is in the set `u` that an operator gives, because of the node `r`. -/
  | member (u j r : Nat)
  /-- That the set `u` with only `y` has it as an element. -/
  | own (u y : Nat)
  /-- What the node `i` means, which says that a set has one element. -/
  | single (i : Nat)
  /-- The elements at an index of arrays that are equal in the cell, because of a node. -/
  | entry (because : Nat) (arrays : List Nat) (index : Val)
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

/-- What the engine tells about a request: which part of it adds what was asked for. -/
def Request.part : Request → String
  | .instance _ .relevant => "e-matching"
  | .instance _ .ground => "e-matching-all"
  | .instance _ .sorts => "enumeration"
  | .counter .. => "model-based"
  | .choice .. => "strategy"
  | .refute _ => "skolemization"
  | .equation .. | .coincidence _ => "equations"
  | .unfold .. => "datatypes"
  | .written _ | .kept .. | .known .. | .difference _ | .entry .. => "arrays"
  | .member .. | .own .. | .single _ => "sets"
  | .product .. | .factor .. | .divide .. => "products"
  | .sum _ => "sums"
  | .witness _ | .order _ | .bit .. | .lift .. | .transfer .. | .collide .. => "bits"
  | .text _ => "strings"

def Request.isInstance (r : Request) : Bool := r matches .instance .. | .counter .. | .choice ..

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
  /-- Enough conflicts have come up to start again from level `0`. -/
  | restart
  | grow (requests : List Request)
  /-- Nothing is left to do but to find out whether the quantifiers hold in this model. -/
  | examine (b : Build)
deriving Inhabited

/-- What the search does next. -/
inductive Move where
  | again
  | guess (t : Nat) (d : Dom)
  /-- Split on a sum, or on another term, and count that. -/
  | sum (t : Nat) (d : Dom)
  | stop (outcome : Outcome)
deriving Inhabited

/-- What a search has done, for the statistics. -/
structure Tally where
  /-- How often a cell was split. -/
  splits : Nat := 0
  /-- How many entries of the trail were undone. -/
  undone : Nat := 0
  /-- How many instances were looked at, and how many of them the cell had already. -/
  tried : Nat := 0
  repeated : Nat := 0
  /-- What has been told of the numbers in `Search.totals`, and of `Search.work`. -/
  told : List (String × Nat) := []
  toldWork : Nat := 0
deriving Inhabited

/-- The state of the search: that of the core, and what it needs for everything else. -/
structure Search extends Core where
  /-- What was added above level `0`, those looked at at higher levels last. -/
  batches : Array Batch := #[]
  /-- How often each term has changed since the last split. -/
  changes : Array Nat := #[]
  changed : Array Nat := #[]
  /-- `follow` was done in this cell, with these terms. -/
  followed : Bool := false
  conflict : Option Conflict := none
  heap : Heap := .ofSize 0
  bump : Float := 1
  /-- The last value of each Boolean. -/
  phase : Array Bool := #[]
  /-- The facts that explain a conflict, by the entry that established each. -/
  needed : Array Dom := #[]
  conflicts : Nat := 0
  tally : Tally := {}
  bounds : Bounds := {}
  classes : Classes := {}
  /-- The terms that matter for why the assertions hold. -/
  relevant : Array Bool := #[]
  /-- The relevant terms, with the length of the trail when they were found. -/
  marks : Array (Nat × Nat) := #[]
  /-- Those of them that are quantifiers. -/
  quantified : Array Nat := #[]
  /-- How much of `trail` and `marks` is as it was when patterns were matched last. -/
  kept : Nat := 0
  keptMarks : Nat := 0
  /-- The terms that had a smaller domain then, or were relevant. -/
  undone : Array Nat := #[]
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
  /-- The equations between bit-vectors that said nothing together when they were last looked at
  (`combine`), and which of them held. -/
  combined : Std.HashMap Nat Bool := {}
  /-- How many times in a row instances were added before anything else was looked at (`maxHasty`). -/
  hasty : Nat := 0
  /-- The place in `Graph.numeric` of the function whose arguments were compared last. -/
  compared : Nat := 0
  /-- The place in `Context.numberSides` or `Context.wordSides` of the last one that was split on because its
  sides were equal. -/
  separated : Nat := 0
  /-- How long the constants that are strings can be, or `0` if that is not bounded (`boundLengths`). -/
  longest : Int := 0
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
  /-- The terms and values of a point with roots, and the cell's suggestion for a model. -/
  point : Option (Array Nat × List Near.Point × Model) := none
  /-- How many such points not to stop at. -/
  skipped : Nat := 0

abbrev SearchM := ReaderT Context (StateM Search)

@[inline] def level : SearchM Nat := return (← get).levels.size

@[inline] def dom (t : Nat) : SearchM Dom := return (← get).doms.getD t .any

/-! ## Explaining deductions -/

/-- The entry plus one that established a fact, among those up to `e`, or `0` if it
held from the start. -/
partial def established (s : Search) (fact : Dom) (e : Nat) : Nat :=
  if e == 0 then 0
  else
    let entry := s.trail[e - 1]!
    if entry.old.subset fact then established s fact entry.previous else e

/-- Facts that suffice for the rule of node `i` to restrict `t` to `target` before
entry `e`. -/
def explainNode (n : Node) (i t : Nat) (target : Dom) (e : Nat) (s : Search) :
    List (Nat × Dom) := Id.run do
  let terms := (i :: n.args).eraseDups
  let mut facts : List (Nat × Nat × Dom) := []
  for u in terms do
    let (d, last) := s.before u e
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
    match (s.before u e).1 with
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
    let facts := (s.before u e).1.facts.map ((u, ·)) ++ (s.before t e).1.facts.map ((t, ·))
    let root := (s.root.getD t .any).meet (s.root.getD u .any)
    let suffice (facts : List (Nat × Dom)) : Bool :=
      let d := facts.foldl (·.meet ·.2) root
      d.isEmpty || d.subset target
    -- Those about `t` come last and are left out first.
    facts.reverse.foldl (init := facts) fun kept l =>
      let less := kept.filter (· != l)
      if suffice less then less else kept

/-- Facts that suffice for a reason to restrict `t` to `target` before entry `e`. -/
def Search.explain (ctx : Context) (s : Search) (r : Reason) (t : Nat) (target : Dom) (e : Nat) :
    List (Nat × Dom) :=
  match r with
  | .node i =>
    let g := ctx.gates.gates[i]!
    if Gate.isPlain g then s.gateFacts i g t (s.truth.get! t) e
    else explainNode ctx.graph.nodes[i]! i t target e s
  -- The first member is the one that was implied.
  | .cover j => s.coverFacts s.starts[j]! 1 e
  | .linear _ | .real _ | .product _ => [] -- only used for conflicts
  | .equal links goal => explainEqual ctx.problem links goal t target e s

/-! ## Shrinking domains -/

/-- A term that keeps changing between two splits is no longer followed after this
many changes, so that `x < y ∧ y < x` does not run forever. It is followed once more before
the next split. For numbers, the simplex finds what many small steps would, so there are few.
That a bit becomes known does not count: there are only so many. -/
def maxChanges : Option Srt → Nat
  | some (.word _) => 8
  | some .int | some .real => 2
  | _ => 30

/-- Look at everything that depends on the domain of a term that is not a Boolean. The core does it for
those that are. -/
def notify (ctx : Context) (s : Search) (t : Nat) : Search :=
  if s.truth.get! t != isOther then s
  else
    -- Take the core out of the state, so that it is updated in place.
    let c := s.toCore
    let s := { s with toCore := {} }
    let c := { c with terms := c.terms.push t }
    let c := if Gate.isGeneral ctx.gates.gates[t]! then c.wait t else c
    { s with toCore := ctx.gates.users[t]!.foldl (·.wait ·) c }

/-- The reason for what follows from equal terms. -/
def Search.reasonFor (ctx : Context) (s : Search) (goal : Goal) : Reason :=
  let args (i : Nat) : List Nat := ctx.graph.nodes[i]!.args
  let pairs := match goal with
    | .same a b => [(a, b)]
    | .equation e => (args e).zip (args e).tail
    | .clash d i j => [((args d)[i]!, (args d)[j]!)]
    | .apart e d i j => (args e).zip [(args d)[i]!, (args d)[j]!]
    | .cycle terms =>
      let next := terms.tail ++ terms.take 1
      terms.zipWith (fun (k, j) (l, _) => ((args k)[j]!, l)) next
  .equal (s.classes.explain ctx.graph pairs) goal

def reasonFor (goal : Goal) : SearchM Reason := return (← get).reasonFor (← read) goal

/-- Why an entry holds, or `none` if it is a guess. -/
def Search.reasonOf (ctx : Context) (s : Search) (entry : Entry) : Option Reason :=
  match entry.why with
  | .goal goal => some (s.reasonFor ctx goal)
  | _ => entry.reason

/-- The lowest level at which what a reason needs holds, or a higher one. It restricts the term
`t`. -/
def basisOf (ctx : Context) (s : Search) (t : Nat) (reason : Reason) : Nat :=
  let last (n u : Nat) : Nat := max n (s.basisAt u)
  let start := s.basisAt t
  match reason with
  | .cover j => max start (s.basisOfCover s.starts[j]!)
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
    let ctx ← read
    let facts := match reason with
      | some r => s.explain ctx r t .empty s.trail.size
      | none => []
    modify fun s => { s with conflict := some { facts, hint := reason } }
    return true
  let ctx ← read
  let sort := ctx.sorts.getD t none
  let new := if sort == some .int then old.clip ctx.greatest new
    else if sort == some .real then shorten old new else new
  if new == old then return false
  let lvl := s.levels.size
  -- The links are only worked out here if they show that this holds at a lower level.
  let reason ← match goal with
    | some g => if s.late then some <$> reasonFor g else pure none
    | none => pure reason
  let basis := match reason with
    | some r => if s.late then basisOf ctx s t r else lvl
    | none => lvl
  let code := reason.elim 0 codeOfReason
  let why : Why := match reason, goal with
    | some r, _ => if code == 0 then .reason r else .guess
    | none, some g => .goal g
    | none, none => .guess
  if s.truth.get! t != isOther then
    modify fun s =>
      let c := s.toCore
      let s := { s with toCore := {} }
      { s with toCore := c.set t new.itv.isTrue code why basis }
    return true
  modify fun s => Id.run do
    let previous := s.last[t]!
    let mut s := { s with
      trail := s.trail.push { term := t, old, previous, code, why, level := lvl, basis }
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

/-- How many steps a node counts as. An operator on bit-vectors looks at their bits, which takes longer. -/
def costOf : Op → Nat
  | .wordUnary .. | .wordBinary .. | .wordLt | .concat _ | .extract .. | .zeroExtend _ | .signExtend .. => 16
  | _ => 1

def visitNode (i : Nat) : SearchM Unit := do
  let ctx ← read
  let g := ctx.gates.gates[i]!
  let cost := if Gate.kind g == 7 then costOf ctx.graph.nodes[i]!.op else 1
  modify fun s =>
    let c := s.toCore
    let s := { s with toCore := {} }
    let c := { c with waiting := c.waiting.set! i false, work := c.work + cost }
    { s with toCore := if Gate.isPlain g then c.visitGate i g else c }
  unless Gate.isGeneral g do return
  let facts : List (Nat × Dom) :=
    let doms := (← get).doms
    implied (doms.getD · .any) i ctx.graph.nodes[i]!
  let mut changed := false
  for (t, d) in facts do
    if (← get).conflict.isNone then
      if ← assign t d (some (.node i)) then changed := true
  if changed then record (.node i)

/-- All members of the cover at `o` are ruled out. -/
def refuteCover (o : Nat) : SearchM Unit := do
  let r := .cover (← get).lits[o - 2]!
  modify fun s => { s with
    conflict := some { facts := s.coverFacts o 0 s.trail.size, hint := some r } }
  record r

/-- Apply the gates and covers, until nothing follows for Booleans. -/
def runCore : SearchM Unit := do
  let gates := (← read).gates
  let clash ← modifyGet fun s =>
    let c := s.toCore
    let s := { s with toCore := {} }
    let c := c.run gates
    (c.clash, { s with toCore := { c with clash := .none } })
  match clash with
  | .none => return
  | .cover o => refuteCover o
  | .gate i l =>
    let t := l / 2
    modify fun s =>
      let facts := s.gateFacts i gates.gates[i]! t (if l % 2 == 1 then 1 else 0) s.trail.size
      { s with conflict := some {
        facts := (t, if l % 2 == 1 then falseDom else trueDom) :: facts, hint := some (.node i) } }
    record (.node i)

/-- Look at a cover that implies something about a term that is not a Boolean, unless that has changed. -/
def visitImplied (o : Nat) : SearchM Unit := do
  let s ← get
  let l := s.lits[o]!
  if s.isExcluded l then refuteCover o
  else
    let (t, d) := s.member l
    let r := .cover s.lits[o - 2]!
    if ← assign t d (some r) then record r

/-- Look at the covers of a term that is not a Boolean. -/
def visitCovers (t : Nat) : SearchM Unit := modify fun s =>
  let c := s.toCore
  let s := { s with toCore := {} }
  { s with toCore := c.visitTerm t }

/-- Apply every rule and cover until nothing changes or there is a conflict. -/
partial def propagate : SearchM Unit := do
  if (← get).conflict.isNone then runCore
  let s ← get
  if s.conflict.isSome then
    modify fun s => { s with
      waiting := s.nodes.foldl (·.set! · false) s.waiting
      nodes := #[], terms := #[], again := #[], implied := #[] }
  else if let some o := s.implied.back? then
    modify fun s => { s with implied := s.implied.pop }
    visitImplied o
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
    let before := classes.work
    let classes := classes.update ctx.graph ctx.equations s.doms s.trail
    (classes.found, { s with
      work := s.work + (classes.work - before), classes := { classes with found := #[] } })
  let mut restricted := false
  for (goal, t) in found do
    let s ← get
    if s.conflict.isSome then break
    let d := match goal with
      | .same a b => s.doms[if t == a then b else a]!
      | .equation _ => trueDom
      | .clash .. | .apart .. => falseDom
      | .cycle _ => .empty
    if s.doms[t]!.subset d then continue
    if s.levels.isEmpty then
      let reason ← reasonFor goal
      if ← assign t d (some reason) then
        record reason
        restricted := true
    else if ← assign t d none goal then restricted := true
  return restricted

/-- Terms that would contain themselves: each is built by a constructor, and its argument with the
index that is given is in the class of the next one. Terms do not contain themselves, so one of these classes has
been merged. This only looks at those that were merged after the last time when there was nothing. -/
def circle (ctx : Context) (s : Search) : List (Nat × Nat) := Id.run do
  let g := ctx.graph
  let c := s.classes
  -- The classes that are done, and those that contain the one that is looked at.
  let mut done : Std.HashSet Nat := {}
  let mut above : Std.HashSet Nat := {}
  for i in [c.uncircled:c.trail.size] do
    let .merge _ start _ := c.trail[i]! | continue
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
  if ctx.graph.uses.datatypes.isEmpty then return
  let found := circle ctx (← get)
  if let (k, _) :: _ := found then
    let reason ← reasonFor (.cycle found)
    if ← assign k .empty (some reason) then record reason
  else modify fun s => { s with
    work := s.work + (s.classes.trail.size - s.classes.uncircled)
    classes := { s.classes with uncircled := s.classes.trail.size } }

/-- Apply every rule and cover, and look for equal terms, until nothing changes or there is a
conflict. What is known of terms that are new comes first, so that no rule has to guess it. -/
partial def saturate : SearchM Unit := do
  if !(← get).classes.pending.isEmpty && (← get).conflict.isNone then let _ ← checkClasses
  propagate
  if (← read).equations.enabled && (← get).conflict.isNone then
    if ← checkClasses then saturate

/-! ## Learning -/

/-- Look at what was added, in the current cell. -/
def Search.look (ctx : Context) (s : Search) (b : Batch) : Search := Id.run do
  let mut s := s
  for i in b.nodes do
    if Gate.kind ctx.gates.gates[i]! != 0 then s := { s with toCore := s.wait i }
  s := { s with again := s.again ++ b.covers }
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
    let s := { s with tally := { s.tally with undone := s.tally.undone + (s.trail.size - start) } }
    -- Take these out of the state, so that they are updated in place.
    let (c, phase, heap) := (s.toCore, s.phase, s.heap)
    let mut undone := s.undone
    let mut s := { s with toCore := {}, phase := #[], heap := .ofSize 0, undone := #[], followed := false }
    for k in [start:s.kept] do undone := undone.push c.trail[k]!.term
    let split (t : Nat) (heap : Heap) : Heap :=
      if !ctx.justify && t < ctx.added then heap.insert t else heap
    let (c, phase, heap) := c.unwind split start phase heap
    -- What a cover implies above the level need not hold below it.
    let c := { c with levels := c.levels.take target, implied := #[], clash := .none }
    s := { s with toCore := c, phase, heap, kept := min s.kept start }
    while s.unsettled.back?.any (·.1 > start) do
      s := { s with settled := s.unsettled.back!.2, unsettled := s.unsettled.pop }
    while s.marks.back?.any (·.1 > start) do
      let t := s.marks.back!.2
      if s.marks.size ≤ s.keptMarks then undone := undone.push t
      s := { s with
        relevant := s.relevant.set! t false, marks := s.marks.pop
        quantified := if s.quantified.back? == some t then s.quantified.pop else s.quantified
        byHead := s.byHead.modify ctx.graph.head[t]! (·.pop) }
    s := { s with undone, keptMarks := min s.keptMarks s.marks.size }
    let (bounds, classes) := (s.bounds, s.classes)
    s := { s with bounds := {}, classes := {} }
    s := { s with
      bounds := bounds.backtrack start
      classes := { classes.backtrack start with pending := #[] } }
    -- What was added and looked at above the level has to be looked at again.
    if s.batches.back?.all (·.level ≤ target) then return s
    let mut again : Batch := { level := target }
    while s.batches.back?.any (·.level > target) do
      again := again.append s.batches.back!
      s := { s with batches := s.batches.pop }
    -- A cover is watched from here on if neither of the members that it is watched by is excluded.
    again := { again with covers := again.covers.filter fun j =>
      let o := s.starts[j]!
      s.lits[o - 1]! < 2 || s.isExcluded s.lits[o]! || s.isExcluded s.lits[o + 1]! }
    s := s.look ctx again
    return if target == 0 then s else { s with batches := s.batches.push again }

/-- Add a cover and the step for it. It has to be looked at (`Search.look`). Returns its number. -/
def Search.push (s : Search) (cover : List (Nat × Dom)) (step : Step) : Nat × Search :=
  let c := s.toCore
  let s := { s with toCore := {} }
  let c := { c with steps := c.steps.push step }
  (c.starts.size, { s with toCore := c.add cover })

/-- Add an axiom to the search and to the steps. -/
def Search.addAxiom (s : Search) (c : Cover) (a : Axiom) : Search := (s.push c (.assume c a)).2

/-- How many levels to undo at most, beyond the one that a conflict depends on, to get to the lowest
one where the learned cover implies something. That is often much lower. But most of what is between
them is about other parts of the problem, and would have to be found again. -/
def maxJump : Nat := 3

/-- A fact that a conflict needs, with the entry that established it. -/
structure Needed where
  place : Nat
  entry : Entry
  fact : Dom
deriving Inhabited

/-- What says that a Boolean is true, or false. Unlike `trueDom` and `falseDom`, these are no more than
what an entry adds. -/
def isOne : Dom := .num (.atLeast 1)
def isZero : Dom := .num (.atMost 0)

/-- What says that a Boolean has its value. -/
@[inline] def Search.valueFact (s : Search) (t : Nat) : Dom :=
  if s.truth.get! t == isTrue then isOne else isZero

/-- Go through what a reason needs to restrict `t` to `fact` before the entry `e`: Booleans, which have
their values, and facts about other terms. -/
@[specialize] def Search.foldReason {β : Type} [Inhabited β] (ctx : Context) (s : Search) (r : Reason)
    (t : Nat) (fact : Dom) (e : Nat) (boolean : β → Nat → β) (other : β → Nat → Dom → β) (init : β) : β :=
  match r with
  | .cover j => Id.run do
    let o := s.starts[j]!
    let mut b := init
    for k in [1:s.lits[o - 1]!] do
      let l := s.lits[o + k]!
      if l < general then b := boolean b (l / 2)
      else
        let (u, d) := s.negated l e
        b := other b u d
    return b
  | .node i =>
    let g := ctx.gates.gates[i]!
    if Gate.isPlain g then
      let r := s.explainGate i g t (s.truth.get! t) e
      let b := boolean init (Gate.low r - 1)
      if Gate.high r == 0 then b else boolean b (Gate.high r - 1)
    else general_ (explainNode ctx.graph.nodes[i]! i t fact e s)
  | r => general_ (s.explain ctx r t fact e)
where
  general_ (facts : List (Nat × Dom)) : β :=
    facts.foldl (init := init) fun b (u, d) =>
      if s.truth.get! u == isOther then other b u d
      else if d.has 0 && d.has 1 then b else boolean b u

/-- What is changed while a conflict is worked out. The rest of the search stays as it is. -/
structure Analysis where
  heap : Heap
  /-- The facts that are needed, by the entry that established each. -/
  needed : Array Dom
  /-- The entries for these. They are ordered by their basis, and then by their place. -/
  queue : Queue := {}

instance : Inhabited Analysis := ⟨{ heap := .ofSize 0, needed := #[] }⟩

/-- Take note that a conflict needs the value of a Boolean. -/
@[inline] def Search.needBoolean (s : Search) (a : Analysis) (t : Nat) : Analysis :=
  let i := s.last[t]!
  if i == 0 then a
  else
    let entry := s.trail[i - 1]!
    if entry.level == 0 then a
    else
      let { heap, needed, queue } := a
      let heap := heap.bump t s.bump
      if needed[i - 1]! matches .any then
        { heap, needed := needed.set! (i - 1) (s.valueFact t)
          queue := queue.insert (entry.basis * s.trail.size + (i - 1)) }
      else { heap, needed, queue }

/-- Take note that a conflict needs a fact, from before the entry `e`. -/
def Search.need (s : Search) (e : Nat) (a : Analysis) (t : Nat) (d : Dom) : Analysis := Id.run do
  let mut a := a
  for fact in d.facts do
    let i := established s fact (s.before t e).2
    if i == 0 then continue
    let entry := s.trail[i - 1]!
    if entry.level == 0 then continue
    if a.needed[i - 1]! matches .any then
      a := { a with queue := a.queue.insert (entry.basis * s.trail.size + (i - 1)) }
    a := { a with needed := a.needed.modify (i - 1) (·.meet fact), heap := a.heap.bump t s.bump }
  return a

/-- What is known about whether facts follow from earlier ones that a conflict needs. -/
structure Shorten where
  /-- For each entry about a Boolean, `1` if the conflict needs it, `2` if it follows, and `3` if it does
  not or if it took too long. -/
  marks : ByteArray
  /-- The same for facts about other terms, by the place of the entry that established them. -/
  holds : Std.HashMap Nat Dom := {}
  fails : Std.HashMap Nat Dom := {}
  /-- The reasons for all that follow, by their places. -/
  reasons : List (Nat × Reason) := []
  /-- How many more reasons can be looked at. -/
  left : Nat

/-- The most reasons to look at to leave out facts of one learned cover. -/
def maxReasons : Nat := 200

/-- Whether a fact, which the entry at `place` established, follows from those that the conflict needs and
that were established before it. `facts` has those about terms that are not Booleans. It cannot if
something it depends on has a basis that none of them has, for which `bases` has a `0`. -/
partial def Search.follows (ctx : Context) (s : Search) (facts : Std.HashMap Nat (List Needed))
    (bases : ByteArray) (place : Nat) (fact : Dom) (k : Shorten) : Bool × Shorten := Id.run do
  let entry := s.trail[place]!
  let boolean := s.truth.get! entry.term != isOther
  if boolean then
    let mark := k.marks.get! place
    if mark ≥ 2 then return (mark == 2, k)
  else
    if k.holds[place]?.any (·.subset fact) then return (true, k)
    if k.fails[place]?.any (fact.subset ·) then return (false, k)
  let fail (k : Shorten) : Bool × Shorten :=
    -- What the conflict needs stays as it is, since other facts can depend on it.
    (false, if boolean then if k.marks.get! place == 1 then k else { k with marks := k.marks.set! place 3 }
      else { k with fails := k.fails.insert place fact })
  if k.left == 0 then return fail k
  let some reason := s.reasonOf ctx entry | return fail k
  let mut k := { k with left := k.left - 1 }
  -- What it depends on, or `none` if it does not follow.
  let marks := k.marks
  let missing : Option (List (Nat × Dom)) :=
    s.foldReason ctx reason entry.term fact place (init := some [])
      (fun missing t => match missing with
        | none => none
        | some l =>
          let i := s.last[t]!
          if i == 0 then missing
          else
            let e := s.trail[i - 1]!
            let mark : UInt8 := marks.get! (i - 1)
            if e.level == 0 || mark == 1 || mark == 2 then missing
            else if mark == 3 || bases.get! e.basis == 0 then none
            else some ((i - 1, s.valueFact t) :: l))
      (fun missing t d => match missing with
        | none => none
        | some l => d.facts.foldl (init := some l) fun missing fact => match missing with
          | none => none
          | some l =>
            let i := established s fact (s.before t place).2
            if i == 0 then missing
            else
              let e := s.trail[i - 1]!
              if e.level == 0 || (facts.getD t []).any fun g => g.place < place && g.fact.subset fact then
                missing
              else if bases.get! e.basis == 0 then none
              else some ((i - 1, fact) :: l))
  let some missing := missing | return fail k
  for (i, fact) in missing do
    let (holds, k') := s.follows ctx facts bases i fact k
    k := k'
    unless holds do return fail k
  k := { k with reasons := (place, reason) :: k.reasons }
  return (true, if boolean then { k with marks := k.marks.set! place 2 }
    else { k with holds := k.holds.insert place fact })

/-- The facts that a conflict depends on, the one with the highest basis first, and the reasons for all
others, in the order in which they have to be applied. The first one is the only one with its basis. If
there is none, the facts hold at level `0`. -/
def Search.analyze (ctx : Context) (s : Search) (conflict : Conflict) :
    (Array Needed × List Reason) × Search := Id.run do
  let size := s.trail.size
  let mut a : Analysis := {
    heap := s.heap, needed := s.needed ++ Array.replicate (size - s.needed.size) .any }
  let s := { s with heap := .ofSize 0, needed := #[], conflict := none, conflicts := s.conflicts + 1 }
  for (t, d) in conflict.facts do
    if s.truth.get! t == isOther then a := s.need size a t d
    else if !(d.has 0 && d.has 1) then a := s.needBoolean a t
  -- Replace the latest needed fact by its explanation, until only one is left with its basis. The
  -- others have a lower one. Those that hold at level `0` are explained too.
  let mut hints : List (Nat × Reason) := []
  let mut facts : Array Needed := #[]
  while true do
    let some key := a.queue.max? | break
    let i := key % size
    let entry := s.trail[i]!
    let fact := a.needed[i]!
    a := { a with queue := a.queue.pop, needed := a.needed.set! i .any }
    let settled := entry.basis > 0 && (!facts.isEmpty ||
      (s.truth.get! entry.term != isOther || fact.hasOpposite) &&
        a.queue.max?.all (· / size < entry.basis))
    match if settled then none else s.reasonOf ctx entry with
    | some r =>
      hints := (i, r) :: hints
      a := s.foldReason ctx r entry.term fact i (s.needBoolean · ·) (s.need i · · ·) a
    | none => facts := facts.push { place := i, entry, fact }
  -- Leave out facts that follow from the rest.
  if facts.size > 2 then
    let mut marks : ByteArray := .mk (Array.replicate size 0)
    let mut bases : ByteArray := .mk (Array.replicate (s.levels.size + 1) 0)
    let mut others : Std.HashMap Nat (List Needed) := {}
    for f in facts do
      bases := bases.set! f.entry.basis 1
      if s.truth.get! f.entry.term != isOther then marks := marks.set! f.place 1
      else others := others.insert f.entry.term (f :: others.getD f.entry.term [])
    let mut k : Shorten := { marks, left := maxReasons }
    let mut kept := #[facts[0]!]
    for f in facts.toList.tail do
      let (holds, k') := s.follows ctx others bases f.place f.fact k
      k := k'
      unless holds do kept := kept.push f
    facts := kept
    hints := k.reasons ++ hints
  let reasons := (hints.mergeSort fun a b => a.1 ≤ b.1).map (·.2) ++ conflict.hint.toList
  return ((facts, reasons), { s with heap := a.heap, needed := a.needed })

/-- Learn from a conflict, and undo at least the level that it depends on. Returns whether the
problem is refuted. -/
def learn (conflict : Conflict) : SearchM Bool := do
  let ctx ← read
  let (facts, reasons) ← modifyGet (·.analyze ctx conflict)
  modify fun s => { s with bump := s.bump * 1.05 }
  if (← get).bump > 1e100 then
    modify fun s => { s with bump := s.bump * 1e-100, heap := s.heap.rescale 1e-100 }
  let some first := facts[0]? |
    -- The facts hold at level 0.
    let j ← modifyGet (·.push [] (.learn [] reasons))
    modify fun s => { s with steps := s.steps.push (.shrink (.cover j)) }
    return true
  let others := facts.toList.tail
  let root := (← get).root
  let negate (f : Needed) (fact : Dom) : Nat × Dom :=
    (f.entry.term, (root.getD f.entry.term .any).complement fact)
  let c := negate first first.fact :: others.flatMap fun f =>
    if f.fact.hasOpposite then [negate f f.fact] else f.fact.facts.map (negate f)
  let implied := others.foldl (fun n f => max n f.entry.basis) 0
  let basis := first.entry.basis
  let target := if implied + maxJump < basis then basis - 1 else min implied (basis - 1)
  backtrack target
  let j ← modifyGet (·.push c (.learn c reasons))
  -- It may imply the same at lower levels, so it is looked at again there.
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
covers cannot, since there are only so many. Returns whether something follows, which can also be what
`propagate` has yet to look at: a cover that is refuted, or that implies something about a term that is
not a Boolean. -/
def followCovers : SearchM Bool := do
  let ctx ← read
  let s ← get
  let size := s.trail.size
  for u in s.changed do
    if s.changes[u]! > maxChanges (ctx.sorts.getD u none) then visitCovers u
  let s ← get
  return s.conflict.isSome || s.trail.size != size || !s.implied.isEmpty || !(s.clash matches .none)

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
    modify fun s => { s with
      levels := s.levels.push s.trail.size, followed := false, late := false
      tally := { s.tally with splits := s.tally.splits + 1 } }
    let _ ← assign t d none

/-- Take note of a comparison that `separate` has found, to split on it. -/
def guessOrder (found : Nat × Nat) : SearchM Move := do
  let (t, place) := found
  modify fun s => { s with separated := place }
  return .guess t (.bool (← get).phase[t]!)

/-- How often to split on a sum exactly where the solution of the simplex suggests it. -/
def maxNear : Nat := 32

/-- A bound for a term with the domain `I` that says more than `d`, if the search has often split on the term. The
solution of the simplex can stay at each new bound, and then the next one is only one less. So the steps get longer,
but do not go further than to the middle of what is left. -/
def farther (I : Itv) (d : Dom) (tries greatest : Nat) : Dom :=
  if tries < maxNear then d
  else
    let step : Int := 2 ^ ((tries - maxNear) % 32)
    match d with
    | .num ⟨none, some k⟩ _ =>
      let far := match I.lo with
        | some l => max (k - step) ((l + k) / 2)
        | none => k - step
      if far.natAbs ≤ greatest then .num (.atMost far) else d
    | .num ⟨some k, none⟩ _ =>
      let far := match I.hi with
        | some h => min (k + step) ((h + k + 1) / 2)
        | none => k + step
      if far.natAbs ≤ greatest then .num (.atLeast far) else d
    | _ => d

/-- Split on a sum, or on another term, and count that. -/
def trySum (t : Nat) (d : Dom) : SearchM Unit := do
  let s ← get
  let tries := s.tried.getD t 0
  let d := farther s.doms[t]!.itv d tries (← read).greatest
  modify fun s => { s with tried := s.tried.insert t (tries + 1) }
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
    | .apply .., args, _ | .read, args, _ | .member, args, _ => .inl (args ++ ctx.graph.tests.getD i [])
    | .witness .., _, _ => .inl []
    | _, args, _ => .inl args
  match next with
  | .inr split => return some split
  | .inl terms =>
    for t in terms do
      if let some split ← justify t then return some split
    modify fun s => { s with
      relevant := s.relevant.set! i true, marks := s.marks.push (s.trail.size, i)
      quantified := if n.op matches .forall .. then s.quantified.push i else s.quantified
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
    if bounds.rows.isEmpty && a.powers.isEmpty && a.absurd.isEmpty && !a.repeated then { s with bounds } else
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

/-- After this much work, a cell is not cut again. -/
def maxCutWork : Nat := 300000

/-- Whether two integers have the same value in the solution of the simplex. `false` can also mean that this takes
more than looking at two variables. -/
@[inline] def areSame (ctx : Context) (bounds : Bounds) (t u : Nat) : Bool :=
  let (v, w) := (ctx.places[t]!, ctx.places[u]!)
  v != 0 && w != 0 &&
    let (x, y) := (bounds.simplex.value[v - 1]!, bounds.simplex.value[w - 1]!)
    x.den == 1 && y.den == 1 && x.num + ctx.linears[t]!.const == y.num + ctx.linears[u]!.const

/-- Add inequalities for terms that are equal because of functions, but not in the solution
of the simplex. Each term is compared with its neighbor in the forest, so that the
explanations are short. Returns whether there were any, or a conflict if two such terms are
never equal. -/
def cutClasses (ctx : Context) (s : Search) (before bounds : Bounds) :
    Except Conflict (Bool × Bounds) := do
  let mut bounds := bounds
  let mut found := false
  for t in ctx.equations.numbers do
    let some (u, _) := s.classes.edge t | continue
    if areSame ctx before t u then continue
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
      if found || !ctx.seeksModels then
        (found, { s with work := s.work + (bounds.simplex.work - before), bounds })
      else
        let different := (ctx.comparisons.filter fun (e, _) => s.doms[e]!.itv.isFalse).map (·.1)
        let (point, work) := bounds.sample a ctx.graph s.doms different
        let (found, bounds) := match point with
          | some hints => bounds.dive a maxDivePivots hints
          | none => (false, bounds)
        let s := { s with work := s.work + (bounds.simplex.work - before) + work, bounds }
        if found || !ctx.seeksRoots || s.point.isSome then (found, s)
        else match s.bounds.sampleNear a ctx.graph s.doms different with
          | (some (terms, points), work) =>
            let s := { s with work := s.work + work }
            if s.skipped > 0 then (false, { s with skipped := s.skipped - 1 })
            -- The search ends here, so that nothing more is worth doing.
            else (true, { s with point := some (terms, points, candidate ctx.problem a s true) })
          | (none, work) => (false, { s with work := s.work + work })

/-- Add inequalities about products and equal terms until the simplex has a solution that
meets all that the cell implies, or until there is a contradiction. -/
def checkCuts : SearchM Unit := do
  let ctx ← read
  settle
  if ctx.linear && ctx.equations.numbers.isEmpty && ctx.arithmetic.realProducts.isEmpty then return
  if ← diveIn then return
  let start := (← get).work
  for _ in [0:maxCutRounds] do
    if (← get).conflict.isSome then return
    if (← get).work > start + maxCutWork then break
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

/-- Tell the simplex about terms that are equal because of functions, as `checkCuts` does. Bounds that keep changing
can contradict each other because of these. Each split would let them change further until then. -/
def checkEqual : SearchM Unit := do
  let ctx ← read
  if ctx.equations.numbers.isEmpty then return
  modify fun s =>
    let bounds := s.bounds
    let s := { s with bounds := {} }
    { s with bounds := bounds.sync }
  settle
  let start := (← get).work
  for _ in [0:maxCutRounds] do
    if (← get).conflict.isSome || (← get).work > start + maxCutWork then return
    let found ← modifyGet fun s =>
      let bounds := s.bounds
      let s := { s with bounds := default }
      if bounds.cuts.size ≥ Bounds.maxCuts then (false, { s with bounds }) else
      let before := bounds.simplex.work
      match cutClasses ctx s bounds bounds with
      | .error conflict => (true, { s with bounds, conflict := some conflict })
      | .ok (found, bounds) =>
        (found, { s with work := s.work + (bounds.simplex.work - before) + 1, bounds })
    if !found || (← get).conflict.isSome then return
    checkLinear
    settle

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
  let isRemainder (t : Nat) : Bool := (equal t).any fun u => g.nodes[u]!.op matches .remainder | .mod _
  -- First those that say that a product is a multiple of another one, as `(2 * b) * t` is of `b * t`.
  let (multiples, others) := equations.partition fun x =>
    x.const == 0 && x.terms.length == 2 && x.terms.all fun (t, _) => isProduct t
  for x in multiples ++ others do
    let x := solved.foldl (init := x) fun x (t, y) => replace x t y
    let pivot := (x.terms.find? fun (t, c) => c.natAbs == 1 && !isProduct t && !isRemainder t) <|>
      -- A remainder that is divided again is a sum with another product.
      if !x.terms.any fun (t, _) => isProduct t then none
      else x.terms.find? fun (t, c) =>
        c.natAbs == 1 && !isProduct t && (equal t).any fun u => g.linears[u]! != .term u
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
        else if isProduct t && isProduct u && (c.natAbs == 1 || d.natAbs == 1) then
          let (t, c, u, d) := if d.natAbs == 1 then (t, c, u, d) else (u, d, t, c)
          let y := (Linear.term t).scale (-d * c)
          solved := (u, y) :: solved.map fun (v, z) => (v, replace z u y)
        else found := x :: found
      | _ => if x.terms.length > 1 then found := x :: found
  found := found.map (solved.foldl (init := ·) fun x (t, y) => replace x t y)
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
be different. Two bit-vectors are told apart by a bit instead. The values are those of the candidate that
the simplex suggests. -/
def violated (ctx : Context) (s : Search) (values : Array (Option Val)) : Option Nat :=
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

/-- Whether the sides of an equation are equal in the solution of the simplex. -/
@[inline] def areEqualIn (ctx : Context) (s : Search) (q : Sides) : Bool :=
  match q.shape with
  | .variables =>
    let (x, y) := (s.bounds.simplex.value[q.first]!, s.bounds.simplex.value[q.second]!)
    if x.den == 1 && y.den == 1 then x.num + q.offset == y.num else x + q.offset == y
  | .number =>
    let x := s.bounds.simplex.value[q.first]!
    x.den == 1 && x.num + q.offset == 0
  | .other =>
    if ctx.sorts[q.left]! == some .real then numberIn ctx s q.left == numberIn ctx s q.right
    else solutionOf ctx s (ctx.linears[q.left]!.sub ctx.linears[q.right]!) == some 0

/-- A comparison to split on, because two integers have to be different, and

* they are equal in the solution of the simplex, or
* they are factors of products that are wrong in it. Their order is an inequality, which can be
  multiplied by others.

If `words` is true, this is about bit-vectors instead, of which both are sums or fields. Also returns the
place of the comparison. The next search starts there (`Search.separated`), since there can be many. -/
def separate (ctx : Context) (s : Search) (words : Bool := false) : Option (Nat × Nat) :=
  let undecided (t : Nat) : Bool := s.doms[t]!.point?.isNone
  let factors := wrongFactors ctx s
  let all := if words then ctx.wordSides else ctx.numberSides
  let look (n : Nat) : Option (Nat × Nat) :=
    let q := all[n]!
    if s.truth.get! q.equation != isFalse then none
    else
      let multiplied := !factors.isEmpty &&
        let x := ctx.linears[q.left]!.sub ctx.linears[q.right]!
        !x.terms.isEmpty && x.terms.all fun (t, _) => factors.contains s.classes.root[t]!
      if (multiplied || areEqualIn ctx s q) && undecided q.less && undecided q.greater &&
          matters ctx s q.equation then
        some (if s.phase[q.less]! then q.greater else q.less, n)
      else none
  let size := all.size
  let start := if s.separated < size then s.separated else 0
  first look start size <|> first look 0 start
where
  /-- The first result for a number from `n` until `stop`. -/
  first (look : Nat → Option (Nat × Nat)) (n stop : Nat) : Option (Nat × Nat) :=
    if n < stop then look n <|> first look (n + 1) stop else none

/-- The most variables to try to move for one term. -/
def maxMoved : Nat := 8

/-- How often to do so before asking for equations, as a term that moves takes others with it. -/
def maxSpreads : Nat := 3

/-- Move an integer in the solution of the simplex to a value that is not in `used`, if some variable that it
depends on has room for that. -/
def moveAway (a : Arithmetic) (s : Simplex) (fixed : Nat → Bool) (x : Linear) (value : Rat)
    (used : Std.HashSet Int) (least greatest : Int) : Option (Rat × Simplex) := Id.run do
  -- How much the term changes with each variable that is not basic.
  let mut slopes : List (Nat × Rat) := []
  let add (slopes : List (Nat × Rat)) (v : Nat) (c : Rat) : List (Nat × Rat) :=
    match slopes.lookup v with
    | some d => (v, c + d) :: slopes.filter (·.1 != v)
    | none => (v, c) :: slopes
  for (t, k) in x.terms do
    let some v := a.varOf[t]? | return none
    match s.rowOf[v]! with
    | none => slopes := add slopes v k
    | some r =>
      let row := s.rows[r]!
      if row.vars.size > maxMoved then continue
      for i in [0:row.vars.size] do
        slopes := add slopes row.vars[i]! (Rational.ratio (k * row.coeffs[i]!) row.den)
  for (v, c) in slopes.take maxMoved do
    if c == 0 || s.isReal[v]! then continue
    let (down, up, step) := s.room v fixed
    let each := c * step
    if each.den != 1 || down == some 0 && up == some 0 then continue
    -- To behind all values that are used, or else to one that is close.
    let behind := ((greatest - value) / each.abs).floor + 1
    let before := ((value - least) / each.abs).floor + 1
    let sign : Int := if 0 < each then 1 else -1
    for n in [sign * behind, -sign * before, 1, -1, 2, -2, 3, -3] do
      let delta : Rat := n * step
      let fits := if 0 ≤ delta then up.all (delta ≤ ·) else down.all (-delta ≤ ·)
      let moved := value + c * delta
      if n != 0 && fits && !used.contains moved.num then
        return some (moved, s.moveTo v { value := s.value[v]! + delta } true)
  return none

/-- Give the terms in these pairs different values in the solution of the simplex where that is possible, and
return whether any has moved. Many integers can have almost any value, and then all are at the same bound. The
search would ask for each two of them whether they are equal. -/
def spread (pairs : List (Nat × Nat)) : SearchM Bool := do
  let ctx ← read
  let s ← get
  let a := ctx.arithmetic
  if s.bounds.simplex.strict then return false
  let pairs := pairs.filter fun (t, _) => ctx.sorts[t]! == some .int
  if pairs.isEmpty then return false
  let isFixed : Nat → Bool :=
    if ctx.linear then fun _ => false
    else
      let terms := a.products.foldl (init := a.factors) fun terms p => terms.push p.node
      let vars := terms.foldl (init := (∅ : Std.HashSet Nat)) fun vars t => match a.varOf[t]? with
        | some v => vars.insert v
        | none => vars
      vars.contains
  let mut used : Std.HashSet Int := {}
  let mut least : Int := 0
  let mut greatest : Int := 0
  for t in ctx.equations.numbers do
    if ctx.sorts[t]! == some .int && matters ctx s t then
      if let some x := solutionOf ctx s ctx.linears[t]! then
        used := used.insert x.num
        least := min least x.num
        greatest := max greatest x.num
  let mut simplex := s.bounds.simplex
  let before := simplex.work
  let mut changed := false
  for (t, u) in pairs do
    let value (t : Nat) : Option Rat :=
      let x := ctx.linears[t]!
      x.terms.foldlM (init := (x.const : Rat)) fun sum (u, k) => do
        return sum + k * simplex.value[← a.varOf[u]?]!
    let some x := value t | continue
    if value u != some x then continue
    let new := moveAway a simplex isFixed ctx.linears[t]! x used least greatest <|>
      moveAway a simplex isFixed ctx.linears[u]! x used least greatest
    if let some (moved, new) := new then
      simplex := new
      changed := true
      used := used.insert moved.num
      least := min least moved.num
      greatest := max greatest moved.num
  modify fun s => { s with
    work := s.work + (simplex.work - before) + ctx.equations.numbers.size
    bounds := { s.bounds with simplex } }
  return changed

/-- The pairs of terms that have to be different because of the node `i`. -/
def differing (ctx : Context) (s : Search) (i : Nat) : List (Nat × Nat) :=
  let value := s.truth.get! i
  if value == isOpen || !matters ctx s i then []
  else match ctx.graph.nodes[i]! with
    | ⟨.eq, [a, b]⟩ => if value == isFalse then [(a, b)] else []
    | ⟨.distinct, args⟩ =>
      if value == isTrue then args.zipIdx.flatMap fun (a, k) => (args.drop (k + 1)).map (a, ·) else []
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

/-- Ask for elements of two arrays with these values, which differ although the arrays are equal in
the cell. If that has been done, the elements are arrays that differ. -/
partial def newEntry (ctx : Context) (because a b : Nat) (x y : Val) : Option Request := do
  let index ← Graph.differsAt x y
  let g := ((Graph.addEntry because [a, b] index).run ctx.graph).2
  if !g.wanted.isEmpty then return .entry because [a, b] index
  let j ← ((Graph.nodeOf index).run g).1
  let op : Op := if g.sorts[a]! matches some (.set _) then .member else .read
  let element (t : Nat) : Option Nat := g.index[(⟨op, [t, j]⟩ : Node)]?
  newEntry ctx because (← element a) (← element b) (← x.read index) (← y.read index)

/-- What the cell needs to know of the elements of sets. For each operator, that is whether something
is in the result, if it matters whether it is in a set that equals the result or an argument. -/
def missingMembers (ctx : Context) (s : Search) : List Request := Id.run do
  let g := ctx.graph
  let u := g.uses
  let root (t : Nat) : Nat := s.classes.root[t]!
  let mut found := []
  for i in u.singletons do
    if matters ctx s i && !g.asked.contains (i, i) then found := .single i :: found
  if u.sets.isEmpty then return found
  -- The nodes that give sets, by the classes of these and of the arguments.
  let mut sets : Std.HashMap Nat (List Nat) := {}
  for t in u.sets do
    -- What is in a set with a value is known from that.
    if !matters ctx s t || (g.value t).isSome then continue
    let n := g.nodes[t]!
    if let ⟨.singleton, [y]⟩ := n then
      unless g.asked.contains (t, t) do found := .own t y :: found
    let args := if n.op matches .setOp _ then n.args else []
    for r in ((t :: args).map root).eraseDups do
      sets := sets.alter r fun l => some (t :: l.getD [])
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for r in u.members do
    if !matters ctx s r then continue
    if let [b, j] := g.nodes[r]!.args then
      for t in sets.getD (root b) [] do
        if seen.contains (t, root j) then continue
        seen := seen.insert (t, root j)
        let known := (g.kept.getD t []).any fun (k, m) =>
          root k == root j && (matters ctx s m || g.asked.contains (r, m))
        unless known do found := .member t j r :: found
  return found

/-- What the cell needs to know of the elements of arrays: those that are written, those that are
read before or after that, those of a given model, and one that shows that two arrays are
different. -/
def missingElements (ctx : Context) (s : Search) : List Request := Id.run do
  let g := ctx.graph
  let u := g.uses
  let hasSets := !(u.sets.isEmpty && u.singletons.isEmpty)
  if u.writes.isEmpty && u.arrays.isEmpty && !hasSets &&
    (g.model.isNone || u.reads.isEmpty && u.members.isEmpty) then return []
  let root (t : Nat) : Nat := s.classes.root[t]!
  let mut found := if hasSets then missingMembers ctx s else []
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
  -- Arrays that are equal in the cell, but not in the model that is given.
  if g.model.isSome then
    let mut values : Std.HashMap Nat (Nat × Val) := {}
    for t in g.ground do
      if g.sorts[t]! matches some (.array ..) | some (.set _) && matters ctx s t then
        let some x := g.value t | continue
        match values[root t]? with
        | none => values := values.insert (root t) (t, x)
        | some (o, y) =>
          if x == y then continue
          if let some request := newEntry ctx t o t y x then found := request :: found
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for r in if g.model.isSome then u.reads ++ u.members else u.reads do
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
          let known := match g.index[(⟨g.nodes[r]!.op, [t, j]⟩ : Node)]? with
            | some n => matters ctx s n || g.asked.contains (r, n)
            | none => false
          unless known do found := .known t r :: found
  return found.reverse

/-- The nodes that say that terms are not distinct, although no two of them are equal in the cell. -/
def coincidences (ctx : Context) (s : Search) : List Request :=
  ctx.graph.uses.distincts.toList.filterMap fun d =>
    if !s.doms[d]!.itv.isFalse || !matters ctx s d || ctx.graph.asked.contains (d, d) then none
    else
      let roots := ctx.graph.nodes[d]!.args.map (s.classes.root[·]!)
      if (Std.HashSet.ofList roots).size < roots.length then none else some (.coincidence d)

/-- A node that says whether something is in what an operator on sets gives or in one of its
arguments, or whether a set is empty that has one element or not, where that is not known. -/
def undecidedMember (ctx : Context) (s : Search) : Option Nat :=
  let g := ctx.graph
  let isOpen (i : Nat) : Bool := s.doms[i]!.point?.isNone
  let member := g.uses.sets.findSome? fun u => (g.kept.getD u []).findSome? fun (j, m) =>
    if isOpen m then some m
    else if g.nodes[u]!.op matches .setOp _ then
      g.nodes[u]!.args.findSome? fun a => (g.index[(⟨.member, [a, j]⟩ : Node)]?).filter isOpen
    else none
  member <|> g.uses.singletons.findSome? fun i => match g.nodes[i]! with
    | ⟨.isSingleton s, [a]⟩ => do
      let z ← g.index[(⟨.emptySet s, []⟩ : Node)]?
      (g.equation a z).filter isOpen
    | _ => none

/-- A node that says that an element is as before, where that is not known, and neither is whether
something was written there. -/
def undecidedElement (ctx : Context) (s : Search) : Option Nat :=
  if ctx.justify then none
  else undecidedMember ctx s <|> ctx.graph.uses.writes.findSome? fun w =>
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
  if ctx.equations.numbers.isEmpty && ctx.structural.isEmpty && g.uses.distincts.isEmpty then
    return (none, [])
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
  for i in g.uses.distincts do
    let args := g.nodes[i]!.args
    if !(g.sorts[args.headD 0]! matches some .int | some .real) then continue
    if !s.doms[i]!.itv.isTrue || !matters ctx s i then continue
    let mut first : Std.HashMap Nat Nat := {}
    for b in args do
      let (code, codes') := (codeOf ctx s b).run codes
      codes := codes'
      match first[code]? with
      | none => first := first.insert code b
      | some a =>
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
that are factors already. With `linked`, it is enough if each inequality has one that is. -/
def missingProducts (ctx : Context) (s : Search) (new : Bool := false) (linked : Bool := false) :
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
  let about (x : Linear) : Bool :=
    if linked then x.terms.any fun (t, _) => roots.contains (root t)
    else x.terms.all fun (t, _) => roots.contains (root t)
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

/-- How often to split on a term before other products are of use. -/
def maxValues : Nat := 8

/-- Products to ask for instead of one more split on the term `t`. If there were many, then it is likely that what
is wrong is so for all values. -/
def linkedProducts (ctx : Context) (s : Search) (t : Nat) : Option (List Request) :=
  if s.tried.getD t 0 < maxValues then none
  else match missingProducts ctx s true true with
    | [] => none
    | products => some (products.map fun (a, b) => .product a b)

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
def mismatch (ctx : Context) (s : Search) (values : Array (Option Val)) : Option (Nat × Dom) := do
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
  else if ctx.graph.sorts[a]! matches some (.array ..) | some (.set _) then some (a, b)
  else match s.classes.built.getD r none, s.classes.built.getD r' none with
    | some i, some j =>
      let (m, n) := (ctx.graph.nodes[i]!, ctx.graph.nodes[j]!)
      if m.op == n.op then (m.args.zip n.args).findSome? fun (x, y) => arraysOf ctx s x y else none
    | _, _ => none

/-- A Boolean without a value in the cell that could make `a` and `b` different, since it is part of what
one of them is built from. -/
partial def booleanOf (ctx : Context) (s : Search) (a b : Nat) : Option Nat :=
  let (r, r') := (s.classes.root.getD a a, s.classes.root.getD b b)
  if r == r' then none
  else if ctx.graph.sorts[a]! == some .bool then [a, b].find? (s.doms[·]!.point?.isNone)
  else match s.classes.built.getD r none, s.classes.built.getD r' none with
    | some i, some j =>
      let (m, n) := (ctx.graph.nodes[i]!, ctx.graph.nodes[j]!)
      if m.op == n.op then (m.args.zip n.args).findSome? fun (x, y) => booleanOf ctx s x y else none
    | _, _ => none

/-- What to do about the first term that does not get the value that it has in the cell: split on
something, or ask for the equation between two arguments. -/
def repair (ctx : Context) (s : Search) (b : Build) : Option ((Nat × Dom) ⊕ Request) :=
  let split (i : Nat) := (splitFor ctx s (fun t => numberOf (b.values[t]!)) i).map .inl
  let compare (u v : Nat) : Option ((Nat × Dom) ⊕ Request) :=
    match ctx.graph.equation u v with
    | none => some (.inr (.equation u v))
    | some e =>
      if s.doms[e]!.point?.isNone then some (.inl (e, .bool true)) else none
  -- No assertion needs these comparisons, so the model was not checked for them. But what is wrong
  -- can follow from one, such as that two indices are different.
  let asked := fun (_ : Unit) => ctx.graph.shared.toList.findSome? fun e => do
    let n := ctx.graph.nodes[e]!
    let known ← s.doms[e]!.point?
    let .bool value ← n.op.eval {} (← n.args.mapM (b.values[·]!)) | none
    if value == (known != 0) then none else split e
  let found := b.wrong.findSome? fun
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
        let same := (differing ctx s i).filter fun (x, y) => b.values[x]! == b.values[y]!
        let arrays := same.findSome? fun (x, y) => arraysOf ctx s x y
        let boolean := same.findSome? fun (x, y) =>
          if ctx.graph.sorts[x]! matches some (.datatype _) then booleanOf ctx s x y else none
        -- Arrays that are equal in the cell, but one of them is built from others.
        let element := match ctx.graph.nodes[i]! with
          | ⟨.eq, [x, y]⟩ =>
            if s.doms[i]!.itv.isTrue && ctx.graph.sorts[x]! matches some (.array ..) | some (.set _) then do
              newEntry ctx i x y (← b.values[x]!) (← b.values[y]!)
            else none
          | _ => none
        if let some request := element then some (.inr request)
        else if let some t := boolean then some (.inl (t, .bool (b.values[t]! != some (.bool true))))
        else match arrays with
        | some (u, v) => compare u v
        | none => split i
    | .equal u v => compare u v
  found <|> asked ()

/-- The most equations between bit-vectors to look at together. -/
def maxLines : Nat := 500

/-- The equations between bit-vectors that have a value in the cell. -/
def wordEquations (ctx : Context) (s : Search) : Array (Nat × Bool) := ctx.words.filterMap fun i =>
  match ctx.graph.nodes[i]! with
  | ⟨.eq, [a, _]⟩ =>
    if ctx.graph.sorts[a]! matches some (.word _) then
      let d := s.doms[i]!.itv
      if d.isTrue then some (i, true) else if d.isFalse then some (i, false) else none
    else none
  | _ => none

/-- A cover that fails in the cell, because the equations between bit-vectors that hold there
imply one that does not, or are contradictory. Each one is solved modulo `2 ^ w` for a term with
an odd coefficient, which is replaced in those that follow. -/
def combine (ctx : Context) (equations : Array (Nat × Bool)) : Option (Cover × Axiom) := Id.run do
  let g := ctx.graph
  let mut lines : Array (Nat × Nat × Linear) := #[]
  let mut goals : Array (Nat × Nat × Linear) := #[]
  for (i, holds) in equations do
    let ⟨.eq, [a, b]⟩ := g.nodes[i]! | continue
    let some (.word w) := g.sorts[a]! | continue
    let x := (g.sums[a]!.sub g.sums[b]!).wrap w
    if x.terms.isEmpty then continue
    if holds then lines := lines.push (i, w, x) else goals := goals.push (i, w, x)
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
    -- For words with one bit, `-1` is the same as `1`.
    let others := ((from_.sub (.term i)).wrap w).terms.map fun (j, k) => (j, -k)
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

/-- Take note of the functions for which something has changed since patterns were matched last: terms that became
relevant or no longer are, and classes and values of terms and arguments. -/
def noteChanges : SearchM Unit := do
  let ctx ← read
  modify fun s => Id.run do
    let g := ctx.graph
    let mut m := s.matching
    let mut (undone, classes) := (s.undone, s.classes)
    let mut s := { s with matching := {}, undone := #[], classes := {} }
    let round := m.round
    let isFunction (i : Nat) : Bool := g.nodes[i]!.op.isFunction
    let mut changed := m.changed
    m := { m with changed := #[] }
    for i in [changed.size:g.nodes.size] do changed := changed.push (if isFunction i then 0 else unknownRound)
    let mark (changed : Array Nat) (i : Nat) : Array Nat :=
      let head := g.head[i]!
      if changed[head]! < round then changed.set! head round else changed
    let note (changed : Array Nat) (t : Nat) : Array Nat :=
      if !ctx.equations.member.getD t false then mark changed t
      else ctx.equations.users[t]!.foldl mark (mark changed t)
    for t in undone do changed := note changed t
    for k in [s.kept:s.trail.size] do changed := note changed s.trail[k]!.term
    for k in [s.keptMarks:s.marks.size] do
      changed := mark changed s.marks[k]!.2
    for r in classes.undone do changed := classes.terms[r]!.foldl note changed
    for k in [classes.kept:classes.trail.size] do
      if let .merge r _ _ := classes.trail[k]! then changed := classes.terms[r]!.foldl note changed
    classes := { classes with undone := #[], kept := classes.trail.size }
    return { s with classes, matching := { m with changed }, kept := s.trail.size, keptMarks := s.marks.size }

/-- Instances that say something new in the cell. If there are none, also returns whether some have to wait, unless
`quick` is true. -/
def findInstances (scope : Scope) (quick : Bool := false) : SearchM (List Request × Bool) := do
  let ctx ← read
  let g := ctx.graph
  -- Keep no reference to the whole state, so that what was matched is updated in place.
  let { doms, classes, quantified := quantifiers, marks, byHead, generation, .. } ← get
  let requests := quantifiers.foldl (init := []) fun requests q =>
    if doms[q]!.itv.isFalse && (g.instances.getD q #[]).all (!·.witness) then
      .refute q :: requests
    else requests
  if !requests.isEmpty then return (requests, false)
  if scope == .relevant then
    modify fun s => { s with
      matching := { s.matching with steps := 0, tried := 0, repeated := 0, round := s.matching.round + 1 } }
    noteChanges
  let byHead := if scope != .ground then byHead else
    g.ground.foldl (init := Array.replicate g.nodes.size #[]) fun byHead i =>
      byHead.modify g.head[i]! (·.push i)
  let v := View.ofCell g doms classes marks byHead
  let mut found : Array Match := #[]
  -- Other scopes have other relations.
  let mut matching ← if scope != .relevant then pure { round := 1 } else modifyGet fun s =>
    (s.matching, { s with matching := {} })
  -- Most matches have to wait, so these are only looked at if there are no others.
  for limit in if quick then [some generation] else [some generation, none] do
    if !found.isEmpty then break
    for q in quantifiers do
      if scope == .sorts && found.size ≥ maxFound then break
      if doms[q]!.itv.isFalse then continue
      let (new, m) := (matches_ v (scope != .sorts) limit q).run matching
      matching := m
      found := found ++ new
  let work := g.nodes.size + matching.steps
  let (tried, repeated) := (matching.tried, matching.repeated)
  modify fun s => { s with
    work := s.work + work
    tally := { s.tally with tried := s.tally.tried + tried, repeated := s.tally.repeated + repeated } }
  if scope == .relevant then modify fun s => { s with matching }
  let early := found.filter (·.generation < generation)
  let refuting := early.filter (·.refutes)
  let chosen := if refuting.isEmpty then early else refuting
  let chosen := chosen.toList.mergeSort fun a b => a.generation ≤ b.generation
  return ((chosen.take maxInstances).map (.instance · scope), early.size < found.size)

/-- The lengths of the constants that are strings. -/
def Context.lengthTerms (ctx : Context) : Array Nat := ctx.textNames.filterMap fun t =>
  match ctx.graph.lengths.getD t none with
  | some ⟨0, [(l, 1)]⟩ => some l
  | _ => none

/-- How long strings can be at first if their lengths are bounded. -/
def firstLength : Int := 8

/-- A bound for all constants that are strings, if one of them is longer in the solution of the simplex. It is
twice as long as the longest one has to be whatever is assumed, except for those that can only have one length. -/
def tooLong (ctx : Context) (s : Search) : Option Int :=
  let lengths := ctx.lengthTerms.filter fun l => s.root[l]!.point?.isNone
  let bound := lengths.foldl (init := firstLength) fun n l => max n (2 * (s.root[l]!.itv.lo.getD 0))
  let isLong (l : Nat) : Bool := bound < ((solutionOf ctx s (.term l)).getD 0).floor
  if lengths.any isLong then some bound else none

/-- How many times in a row to add instances before anything else that the cell needs, such as products. -/
def maxHasty : Nat := 8

/-- What to do in a cell in which every Boolean that matters has a value. The search does that when this has
returned, because a reference to an old state would let every change copy what is in it. -/
def choose : SearchM Move := do
  let ctx ← read
  let a := ctx.arithmetic
  -- Every Boolean that matters has a value.
  modify fun s =>
    let bounds := s.bounds
    let s := { s with bounds := {} }
    { s with bounds := bounds.sync }
  checkCuts
  if (← get).conflict.isNone then checkCircles
  if (← get).conflict.isSome then return .again
  if ctx.justify && (← get).hasty < maxHasty then
    let (instances, _) ← findInstances .relevant true
    unless instances.isEmpty do
      modify fun s => { s with hasty := s.hasty + 1 }
      return .stop <| .grow instances
  let s ← get
  -- Fewer equations than those that said nothing together do not say anything either.
  let equations := wordEquations ctx s
  if equations.any fun (i, holds) => s.combined[i]? != some holds then
    if let some (c, a) := combine ctx equations then
      modify fun s => Id.run do
        let batch := { level := s.levels.size, covers := #[s.starts.size] }
        let s := (s.addAxiom c a).look ctx batch
        return if s.levels.isEmpty then s else { s with batches := s.batches.push batch }
      return .again
    if equations.size ≤ maxLines then
      modify fun s => { s with combined := .ofList equations.toList }
  if let some (t, d) := undecidedDivisor ctx s then
    return .guess t d
  -- The values of the nodes in the candidate that the simplex suggests, if the problem does not grow.
  let mut values := #[]
  unless ctx.grows do
    -- The candidate has the values of the simplex if those are integers. To see that they make
    -- terms equal that have to differ, it is not needed.
    if ctx.linear && (fractional a s).isNone then
      if let some found := separate ctx s then
        return ← guessOrder found
    for suggest in if ctx.linear then [true] else [true, false] do
      let m := candidate ctx.problem a s suggest
      modify fun s => { s with work := s.work + ctx.problem.nodes.size }
      let found := ctx.problem.values m
      if ctx.problem.asserts.all (found.getD · none == some (.bool true)) then return .stop <| .done (.candidate m)
      if suggest then values := found
  if ctx.rich then
    if let some found := separate ctx s true then
      return ← guessOrder found
    let (split, bits) := positions ctx s
    if let some (t, d) := split then
      return .guess t d
    unless bits.isEmpty do return .stop <| .grow bits
  if ctx.grows then
    -- With products, the numbers can grow so much that splitting on fractions does not end.
    if (ctx.linear || s.fractions < maxFractions) && (fractional a s).isSome then
      modify fun s => { s with fractions := s.fractions + 1 }
      checkRows
      if (← get).conflict.isSome then return .again
      if let some (t, x) := fractionalSum ctx (← get) then
        return .sum t (integral x)
      if let some (t, x) := fractional a (← get) then
        return .guess t (integral x)
      -- What follows needs the state from before.
      return .again
    modify fun s => { s with fractions := s.fractions - 1 }
    if let some found := separate ctx s then
      return ← guessOrder found
    if let some (t, d) := mismatchedWord ctx s then
      modify fun s => { s with work := s.work + ctx.words.size }
      return .guess t d
    let elements := coincidences ctx s ++ missingElements ctx s
    unless elements.isEmpty do return .stop <| .grow elements
    if let some q := undecidedElement ctx s then
      return .guess q (.bool true)
    let (split, unfolds) := incomplete ctx s
    if let some (t, d) := split then
      return .guess t d
    let mut words := {}
    unless ctx.graph.defined.isEmpty do
      modify fun s => { s with work := s.work + ctx.graph.nodes.size }
      match (textView ctx s).solve with
      | .needs (.split t d :: _) =>
        return .guess t d
      | .needs [] => return .stop <| .done (.unknown "strings that differ in the cell")
      | .needs needs =>
        if s.longest == 0 then
          if let some n := tooLong ctx s then
            modify fun s => { s with longest := n }
            backtrack 0
            return .again
        return .stop <| .grow (needs.map .text)
      | .words all => words := all
      | .unknown why => return .stop <| .done (.unknown why)
    let mut (undecided, pairs) := shared ctx s
    modify fun s => { s with work := s.work + ctx.graph.nodes.size }
    for _ in [0:maxSpreads] do
      if undecided.isSome || pairs.isEmpty then break
      unless ← spread pairs do break
      let s ← get
      if let some found := separate ctx s then
        return ← guessOrder found
      (undecided, pairs) := shared ctx s
      modify fun s => { s with work := s.work + ctx.graph.nodes.size }
    let s ← get
    -- Assume that the numbers are equal. If that is refuted, the simplex has to move.
    if let some (e, place) := undecided then
      modify fun s => { s with compared := place }
      return .guess e (.bool true)
    -- The first sums that the search splits on come before new products.
    match if s.tried.size < maxFirst then wrongMultiple ctx s else none with
    | some (.inl (t, d)) =>
      if !s.tried.contains t then
        return .sum t d
    | some (.inr request) => return .stop <| .grow [request]
    | none => pure ()
    -- An equation of the problem can be false in the cell without being looked at.
    let missing (a b : Nat) : Bool := (ctx.graph.equation a b).all (!matters ctx s ·)
    let mut requests := pairs.filterMap fun (a, b) =>
      if missing a b then some (.equation a b) else none
    requests := unfolds ++ knownDivisions ctx s ++ (missingProducts ctx s).map (fun (a, b) => .product a b) ++ requests
    let mut (instances, waiting) := ([], false)
    -- Keep no reference to what was matched, so that it is updated in place.
    let s := { s with matching := {} }
    modify fun s => { s with hasty := 0 }
    if ctx.justify then (instances, waiting) ← findInstances .relevant
    if requests.isEmpty && instances.isEmpty then
      requests := (missingProducts ctx s true).map fun (a, b) => .product a b
    if ctx.justify then
      -- Look further when there is nothing more to find.
      if requests.isEmpty && instances.isEmpty then
        match wrongValue ctx s (wrongMultiple ctx s) with
        | some (.inl (t, d)) =>
          if let some products := linkedProducts ctx s t then return .stop <| .grow products
          return .sum t d
        | some (.inr request) => return .stop <| .grow [request]
        | none => pure ()
      if requests.isEmpty && instances.isEmpty && !waiting then
        (instances, waiting) ← findInstances .ground
      requests := requests ++ instances
      if requests.isEmpty && waiting then
        modify fun s => { s with generation := s.generation + 1 }
        -- The cell says little if so many instances hold in it, so choose again.
        backtrack 0
        return .again
    unless requests.isEmpty do return .stop <| .grow requests
    let passed := ctx.justify && !s.examined && s.models % maxModels == maxModels - 1
    if !s.examined && !passed then
      let b := { sketch ctx s with texts := words }.build
      modify fun s => { s with work := s.work + ctx.graph.nodes.size }
      let holds := ctx.problem.asserts.all fun a => b.values[a]! == some (.bool true)
      -- The assertions do not say what the instances of a quantifier are.
      if ctx.justify then
        if holds && b.wrong.isEmpty then return .stop <| .examine b
      else if holds then return .stop <| .done (.candidate (b.model ctx.graph))
      modify fun s => { s with forProduct := !s.forProduct }
      if s.forProduct then
        match wrongValue ctx s (wrongMultiple ctx s) with
        | some (.inl (t, d)) =>
          if let some products := linkedProducts ctx s t then return .stop <| .grow products
          return .sum t d
        | some (.inr request) => return .stop <| .grow [request]
        | none => pure ()
      if let some split := repair ctx s b then
        match split with
        | .inl (t, d) =>
          return .guess t d
        | .inr request => return .stop <| .grow [request]
    if ctx.justify then
      modify fun s => { s with models := s.models + 1 }
      let (others, later) ← findInstances .sorts
      let others := if passed then others.take maxPassed else others
      unless others.isEmpty do return .stop <| .grow others
      if later then
        modify fun s => { s with generation := s.generation + 1 }
        backtrack 0
        return .again
      if passed then return .again
  else
    if ctx.linear then
      if (fractional a s).isSome then
        checkRows
        if (← get).conflict.isSome then return .again
        if let some (t, x) := fractional a (← get) then
          return .guess t (integral x)
        -- What follows needs the state from before.
        return .again
    if let some t := violated ctx s values then
      return .guess t (.bool s.phase[t]!)
  modify fun s => { s with forProduct := !s.forProduct }
  match wrongValue ctx s (if s.forProduct then wrongMultiple ctx s else none) with
  | some (.inl (t, d)) =>
    return .sum t d
  | some (.inr request) => return .stop <| .grow [request]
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
    if values.isEmpty then values := ctx.problem.values (candidate ctx.problem a s true)
    match mismatch ctx s values with
    | none =>
      if ← follow then return .again
      else return .stop <| .done (.unknown "a cell that cannot be split")
    | some (t, d) =>
      return .guess t d
  | some (t, _) =>
    let I := (s.doms.getD t .any).itv
    let v := closest 0 I
    return .guess t (.num (if I.hi == some v then .atLeast v else .atMost v))

/-- The next length to bound, with the bound. The search could look for a string of each length without end, where
only another assumption is wrong. So once a string is long (`tooLong`), the lengths of all constants are bounded
before anything else is assumed. If one of them has to be longer, the bound doubles. -/
def boundLengths : SearchM (Option (Nat × Dom)) := do
  let ctx ← read
  let s ← get
  -- Later assumptions come after these bounds.
  if s.longest == 0 || s.levels.size > ctx.textNames.size then return none
  let lengths := ctx.lengthTerms.filter fun l => s.root[l]!.point?.isNone
  let least := lengths.foldl (init := 0) fun n l => max n (s.doms[l]!.itv.lo.getD 0)
  if s.longest < least then
    modify fun s => { s with longest := 2 * least }
    backtrack 0
  let s ← get
  return (lengths.find? fun l => s.doms[l]!.itv.hi.all (s.longest < ·)).map (·, .num (.atMost s.longest))

/-- Search until `nextRestart` conflicts have come up, or something else has to be done first. -/
partial def loop (limit nextRestart : Nat) : SearchM Outcome := do
  saturate
  if (← get).work > limit then return .done (.unknown "step limit reached")
  if (← get).point.isSome then return .done (.unknown "the values are not rational")
  if (← get).conflict.isNone then checkLinear
  if let some conflict := (← get).conflict then
    if ← learn conflict then return .done .unsat
    loop limit nextRestart
  else if (← get).conflicts ≥ nextRestart then
    backtrack 0
    return .restart
  else if ← follow then
    checkEqual
    -- This comes before the next split, so that going back does not lose what follows.
    loop limit nextRestart
  else if let some (t, d) ← boundLengths then
    guess t d
    loop limit nextRestart
  else if let some (t, first) ← nextSplit then
    guess t (.bool first)
    loop limit nextRestart
  else if ← followCovers then loop limit nextRestart
  else
    match ← choose with
    | .again => loop limit nextRestart
    | .guess t d =>
      guess t d
      loop limit nextRestart
    | .sum t d =>
      trySum t d
      loop limit nextRestart
    | .stop outcome => return outcome

/-- The numbers for the statistics, from the start of the search on. -/
def Search.totals (s : Search) : List (String × Nat) :=
  let { conflicts, tally, trail, bounds, .. } := s
  [("conflicts", conflicts), ("decisions", tally.splits),
   ("propagations", tally.undone + trail.size - tally.splits), ("pivots", bounds.simplex.pivots),
   ("tried", tally.tried), ("repeated", tally.repeated)]

/-- The most cuts to keep in the next round. With more, the simplex starts again without any. -/
def maxKeptCuts : Nat := 1000

/-- Search, and tell what was done after each restart and at the end. -/
partial def searchOn (limit : Nat) (ctx : Context) (inner : Bool) (restarts : Nat) (s : Search) :
    Traced (Outcome × Search) := do
  let nextRestart := s.conflicts + 100 * luby restarts
  let run : SearchM (Outcome × List (String × Nat)) := do
    let outcome ← loop limit nextRestart
    if (← get).bounds.cuts.size > maxKeptCuts then backtrack 0
    let counts ← modifyGet fun s =>
      let totals := s.totals
      let { told, toldWork, .. } := s.tally
      (since told totals ++ [("steps", s.work - toldWork)],
        { s with tally := { s.tally with told := totals, toldWork := s.work } })
    return (outcome, ("restarts", if outcome matches .restart then 1 else 0) :: counts)
  let ((outcome, counts), s) := (run.run ctx).run s
  let words := match outcome with
    | .done .unsat => [("result", "refuted")]
    | .done (.sat _) | .done (.candidate _) | .examine _ => [("result", "model")]
    | .done _ => [("result", "limit")]
    | .restart | .grow _ => []
  tell { part := "search", words, counts, inner }
  match outcome with
  | .restart => searchOn limit ctx inner (restarts + 1) s
  | outcome => return (outcome, s)

/-! ## Rounds -/

/-- What `Context.places` says about a term. -/
def placeOf (g : Graph) (a : Arithmetic) (t : Nat) : Nat :=
  if g.sorts[t]! == some .int then
    match g.linears[t]! with
    | ⟨_, [(u, 1)]⟩ => match a.varOf[u]? with
      | some v => v + 1
      | none => 0
    | _ => 0
  else 0

/-- What `separate` looks at for a comparison. `true` says that it is about bit-vectors. -/
def sidesOf (g : Graph) (a : Arithmetic) : Nat × Nat × Nat → Option (Bool × Sides)
  | (equation, less, greater) => match g.nodes[equation]! with
    | ⟨.eq, [left, right]⟩ => do
      let q : Sides := { equation, less, greater, left, right }
      let isKnown (t : Nat) : Bool := g.index.contains ⟨.wordToInt, [t]⟩ || g.linears[t]!.terms.isEmpty
      let simple : Sides := match g.linears[left]!, g.linears[right]! with
        | ⟨c, [(t, 1)]⟩, ⟨d, [(u, 1)]⟩ => match a.varOf[t]?, a.varOf[u]? with
          | some v, some w => { q with shape := .variables, first := v, second := w, offset := c - d }
          | _, _ => q
        | ⟨c, [(t, 1)]⟩, ⟨d, []⟩ | ⟨d, []⟩, ⟨c, [(t, 1)]⟩ => match a.varOf[t]? with
          | some v => { q with shape := .number, first := v, offset := c - d }
          | none => q
        | _, _ => q
      match g.sorts[left]! with
      | some .int => some (false, simple)
      | some .real => some (false, q)
      | some (.word _) => if isKnown left && isKnown right then some (true, simple) else none
      | _ => none
    | _ => none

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
  let isBool (i : Nat) : Bool := g.sorts.getD i none == some .bool
  let isInt (i : Nat) : Bool := g.sorts.getD i none == some .int
  let gates : Gates := {
    users := u.ruled
    gates := (Array.range' start (n - start)).foldl (init := ctx.gates.gates) fun gates i =>
      let node := g.nodes[i]!
      gates.push (gateOf isBool (quiet node.op g.sorts[i]!) i node isInt) }
  let mut ctx := { ctx with
    graph := g, problem, sorts := g.sorts, linears := g.linears, equations
    comparisons := ctx.comparisons ++ comparisons
    structural := u.structural, divisions := u.divisions, words := u.words, gates
    numbers := u.constants, linear := u.linear
    textNames := ctx.textNames ++ nodes.filter fun i =>
      g.sorts[i]! == some .string && g.nodes[i]!.op matches .const ..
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
  let doms := if start == 0 then (initial problem).doms else s.doms ++ fresh
  s := { s with
    doms, root := if start == 0 then doms else s.root ++ fresh
    truth := (Array.range' start (n - start)).foldl (init := s.truth) fun truth i =>
      truth.push (if isBool i then truthOf doms[i]! else isOther)
    last := grow s.last 0, waiting := grow s.waiting false
    watches := grow (grow s.watches #[]) #[], others := grow s.others #[]
    changes := grow s.changes 0, phase := grow s.phase false
    relevant := grow s.relevant false, followed := false, examined := s.examined && start == n
    byHead := grow s.byHead #[]
    heap := splits.foldr (fun t h => h.insert t) (heap.extend (n - start))
    added := s.added ++ added }
  -- The rules for open nodes say nothing, nor do those for nodes with values.
  for i in [start:n] do
    if g.isOpen i || (g.value i).isSome then s := { s with waiting := s.waiting.set! i true }
  let covers := Array.range' s.starts.size new.size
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
      (a, { b with
        seen := s.trail.size
        simplex := { b.simplex with pivots := b.simplex.pivots + bounds.simplex.pivots } }, causes)
    else bounds.extend arithmetic g problem start
      (joined.filter (g.sorts[·]! matches some .int | some .real | some (.word _)))
  s := { s with bounds }
  let sides := ctx.comparisons.filterMap (sidesOf g arithmetic)
  let select (words : Bool) : Array Sides :=
    sides.filterMap fun (isWord, q) => if isWord == words then some q else none
  let places := equations.numbers.foldl (init := Array.replicate n 0) fun places t =>
    places.set! t (placeOf g arithmetic t)
  ctx := { ctx with arithmetic, numberSides := select false, wordSides := select true, places }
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
    | .instance m _ =>
      modify ({ · with current := m.generation + 1 })
      let sorts := ((← get).variables m.quantifier).1.map (·.2)
      let terms ← (m.terms.zip sorts).mapM fun (t, s) => match t with
        | some t => pure t
        | none => Graph.anyOf s
      let i ← Graph.instantiate m.quantifier (← expandTerms m.quantifier terms)
      let c ← add i false
      covers := covers.push (c, .instance i)
    | .counter c q vars exact chosen =>
      modify ({ · with current := c.graph.generation[q]! + 1 })
      if let some terms ← c.terms vars exact chosen then
        let i ← Graph.instantiate q terms
        covers := covers.push (← add i false, .instance i)
    | .choice q choices =>
      let g ← get
      modify ({ · with current := g.generation[q]! + 1, chosen := g.chosen.insert (q, choices) })
      let terms ← choices.mapM fun
        | .number x => Graph.addQuotient x.sum.const x.sum.terms x.den
        | .flag b => Graph.add ⟨.bool b, []⟩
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
    | .coincidence d =>
      let g ← get
      modify ({ · with current := g.generation[d]!, asked := g.asked.insert (d, d) })
      Graph.addCoincidence d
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
    | .member u j r =>
      let g ← get
      modify ({ · with current := max g.generation[u]! g.generation[j]! })
      covers := covers ++ (← Graph.addMember u j r)
    | .own u y =>
      let g ← get
      modify ({ · with current := g.generation[u]!, asked := g.asked.insert (u, u) })
      covers := covers ++ (← Graph.addMember u y u)
    | .single i =>
      let g ← get
      modify ({ · with current := g.generation[i]!, asked := g.asked.insert (i, i) })
      covers := covers ++ (← Graph.addSingle i)
    | .known t r =>
      let g ← get
      modify ({ · with current := max g.generation[t]! g.generation[r]! })
      Graph.addKnown t r
    | .entry because arrays index =>
      let g ← get
      modify ({ · with current := g.generation[because]! })
      Graph.addEntry because arrays index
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

/-- Add what was asked for, one kind after the other, and tell how much that was. -/
def addAll (requests : List Request) (g : Graph) (inner : Bool) :
    Traced (Array (Cover × Axiom) × Graph) := do
  let mut g := g
  let mut covers := #[]
  for some_ in requests.splitBy (·.part == ·.part) do
    let start := g.nodes.size
    let (new, g') := (addRequests some_).run g
    g := g'
    covers := covers ++ new
    let isInstance := some_.any (·.isInstance)
    tell {
      part := ((some_.head?.map (·.part)).getD ""), inner
      shares := [(if isInstance then "instances" else "requests", some_.length)]
      counts := [("terms", g.nodes.size - start)] }
  return (covers, g)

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

/-- The instances that a strategy says next, given the values of the nodes. -/
def choicesFor (g : Graph) (s : Search) (values : Array (Option Val)) : List Request :=
  match g.strategy with
  | none => []
  | some strategy =>
    let valueOf (i : Nat) : Option Val := values.getD i none <|> g.value i
    (s.marks.map (·.2)).toList.filterMap fun q => do
      if !(g.nodes[q]!.op matches .forall ..) || !s.doms[q]!.itv.isTrue then none
      return .choice q (← strategy.choose g valueOf q)

/-- The most quantifiers to find counterexamples for at one time. -/
def maxCounters : Nat := 10

/-- How deep searches for counterexamples may be nested. -/
def maxDepth : Nat := 12

mutual

/-- Search in larger and larger graphs. The nodes from `start` on and the covers `new` have
not been looked at. If terms may be added, there are also some for axioms. -/
partial def rounds (p : Problem) (limit : Nat) (g : Graph) (start : Nat)
    (new : Array (Cover × Axiom)) (ctx : Context) (s : Search) (rich : Bool) (depth : Nat := 0) :
    Traced (Verdict × Graph × Search) := do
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
  let inner := depth > 0
  let next (requests : List Request) (g : Graph) (ctx : Context) (s : Search) :
      Traced (Verdict × Graph × Search) := do
    -- Forget the graph in the context, so that it is updated in place.
    let ctx := { ctx with
      graph := {}, problem := { p with nodes := #[] }, sorts := #[], linears := #[]
      gates := { ctx.gates with users := #[] }
      equations := {
        numbers := ctx.equations.numbers, joined := ctx.equations.joined, shapes := ctx.equations.shapes }
      structural := #[], divisions := #[], words := #[], numbers := #[] }
    let start := g.nodes.size
    let (new, g) ← addAll requests g inner
    if requests.any (· matches .text _) && new.isEmpty && g.nodes.size == start &&
        g.clauses.size == g.stated && g.pending.isEmpty then
      return (.unknown "nothing more to say about strings", g, s)
    else rounds p limit g start new ctx { s with work := s.work + g.nodes.size } rich depth
  -- What a search inside this one has done was told there.
  let addWork (s : Search) (work : Nat) : Search :=
    { s with work := s.work + work, tally := { s.tally with toldWork := s.tally.toldWork + work } }
  match ← searchOn limit ctx inner 1 s with
  | (.done .unsat, s) => return (.refuted, g, s)
  | (.done (.sat m), s) | (.done (.candidate m), s) => return (.model m none, g, s)
  | (.done (.unknown r), s) | (.done (.hopeless r), s) => return (.unknown r, g, s)
  | (.restart, s) => return (.unknown "a search that did not go on", g, s)
  | (.grow requests, s) => next requests g ctx s
  | (.examine b, s) =>
    let choices := choicesFor g s b.values
    if !choices.isEmpty then next choices g ctx s else
    let m := g.model.getD (b.model g true)
    let (answer, work) ← counterexamples (limit - s.work) g s m b depth
    let s := { addWork s work with models := s.models + 1 }
    let verdict := match answer with
      | some [] => "holds"
      | some _ => "wrong"
      | none => "unknown"
    tell { part := "model-check", inner, words := [("model", verdict)], counts := [("models", 1)] }
    match answer with
    | some [] =>
      if g.model.isSome then return (.found b, g, s)
      else
        let (c, work) ← certify p (limit - s.work) g s m b
        let s := addWork s work
        tell { part := "certificate", inner, words := [("found", toString c.isSome)] }
        match c with
        | some c => return (.model m c, g, s)
        | none => next [] g ctx { s with examined := true }
    | some requests => next requests g ctx s
    | none => next [] g ctx { s with examined := true }

/-- Look for values for which a quantifier that is true in the cell is false in the model, and
return instances that rule out the model. There are none if all quantifiers hold, and `none` means
that this did not find out. Also returns the work that was done. -/
partial def counterexamples (limit : Nat) (g : Graph) (s : Search) (m : Model) (b : Build)
    (depth : Nat) : Traced (Option (List Request) × Nat) := do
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
    let (verdict, h, t) ← rounds p (limit - work) h 0 #[] ctx {} true (depth + 1)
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
        -- Those terms that say most, if the instance is false in the model. New terms can have no
        -- value there, and then it may not say anything about this model.
        let choose (exact certain : Bool) : Option Request := do
          let (terms, g') := (c.terms vars exact chosen).run given
          let terms ← terms
          let (i, g') := (Graph.instantiate q terms).run g'
          let value := g'.value i.result
          if value == some (.bool true) || certain && value.isNone then none
          else some (.counter c q vars exact chosen)
        let some r := choose false true <|> choose true true <|> choose false false <|>
          choose true false | return (none, work)
        requests := r :: requests
      active := active.filter (!failed.contains ·)
      if active.isEmpty then return (some requests, work)
    | _ => return (if requests.isEmpty then none else some requests, work)
  return (some requests, work)

/-- Show that the assertions hold in a model, given that no counterexample was found. -/
partial def certify (p : Problem) (limit : Nat) (g : Graph) (s : Search) (m : Model) (b : Build) :
    Traced (Option Certificate × Nat) := do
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
            quantifier := q, terms := terms.map some, generation := 0, refutes := false } .sorts :: requests
  let q : Problem := { asserts := #[root] }
  let (new, all) := (addRequests requests).run h
  let ctx : Context := { problem := q, added := all.nodes.size, rich := true }
  let (verdict, last, t) ← rounds q limit all 0 new ctx {} true 1
  let c : Certificate := {
    nodes := last.nodes.extract p.nodes.size, index := last.index, open_, root, steps := t.steps }
  match verdict with
  | .refuted => return (if c.check p m then some c else none, t.work)
  | _ => return (none, t.work)

end

/-- A model, and why the assertions hold in it by a strategy. That is not checked yet. -/
def certifyWith (strategy : Game.Strategy) (p : Problem) (limit : Nat) :
    Traced (Option (Model × Certificate)) := do
  let values := strategy.constants (Graph.ofProblem p)
  let tables := p.nodes.size.fold (init := {}) fun i _ tables => match p.nodes[i].op with
    | .const x s => match values.lookup i <|> s.default with
      | some v => tables.insert ⟨x, [], s⟩ { default := v }
      | none => tables
    | _ => tables
  let m : Model := { tables }
  let start : Graph := { p.nodes.foldl Graph.push { model := some m } with strategy }
  let open_ := p.asserts.toList.filter fun a => start.value a != some (.bool true)
  let (root, start) := (deny open_).run start
  let q : Problem := { asserts := #[root] }
  let ctx : Context := { problem := q, added := start.nodes.size, rich := true }
  let (verdict, last, t) ← rounds q limit start 0 #[] ctx {} true 1
  let c : Certificate := {
    nodes := last.nodes.extract p.nodes.size, index := last.index, open_, root, steps := t.steps }
  return if verdict matches .refuted then some (m, c) else none

/-- What to tell when evidence with this many steps has been checked. -/
def tellCheck (accepted : Bool) (steps : Nat) (proof : Option (Unit → Proof) := none) : Traced Unit :=
  tell { part := "check", words := [("accepted", toString accepted)], counts := [("checked", steps)], proof }

/-- What a search shows, after checking it. -/
def conclude (p : Problem) : Verdict × Graph × Search → Traced Claim
  | (.refuted, g, s) => do
    let q := p.extend (g.nodes.extract p.nodes.size)
    let accepted := q.wellFormed && check q g.index s.steps
    let steps := s.steps
    tellCheck accepted steps.size (if accepted then some fun _ => Explain.proof q steps else none)
    return if accepted then .unsat else .unknown "the refutation was rejected"
  | (.model m none, _) => return .candidate m
  | (.model m (some c), _) => do
    let accepted := c.check p m
    tellCheck accepted c.steps.size
    return if accepted then .sat m else .unknown "the certificate was rejected"
  | (.found _, _) => return .unknown "a model that was not examined"
  | (.unknown r, _) => return .unknown r

/-- Tell that a search starts, in one of several ways. -/
def tellAttempt (way : String) (limit : Nat) : Traced Unit :=
  tell {
    phase := .note, part := "attempt", words := [("way", way), ("limit", toString limit)]
    counts := [("attempts", 1)] }

/-- Search for a model or a refutation, and check a refutation. With `rich`, terms may be
added. Without `seeksModels`, it is mostly about a refutation. -/
def attempt (p : Problem) (rich : Bool) (limit : Nat) (completes : Bool := false)
    (seeksModels : Bool := true) : Traced Claim := do
  if (initial p).empty then return .unknown "an assertion that is not Boolean"
  else
    tellAttempt (if completes then "all-products" else if rich then "full" else "no-new-terms") limit
    let ctx := { problem := { p with nodes := #[] }, added := p.nodes.size, rich, seeksModels }
    let g := Graph.ofProblem p
    let hasQuantifiers := p.nodes.any (·.op matches .forall ..)
    let definitions := if rich && hasQuantifiers then definitionsOf p g.sorts else {}
    conclude p (← rounds p limit { g with completes, definitions } 0 #[] ctx {} rich)

/-- Use the strategy of whoever has won the game for a problem. -/
def attemptWith (strategy : Game.Strategy) (p : Problem) (limit : Nat) : Traced Claim := do
  tellAttempt "strategy" limit
  if strategy.holds then match ← certifyWith strategy p limit with
    | some (m, c) =>
      let accepted := c.check p m
      tellCheck accepted c.steps.size
      return if accepted then .sat m else .unknown "a certificate was not accepted"
    | none => return .unknown "the strategy was not enough"
  else
    let ctx := { problem := { p with nodes := #[] }, added := p.nodes.size, rich := true }
    conclude p (← rounds p limit { Graph.ofProblem p with strategy } 0 #[] ctx {} true)

/-- Take turns between a search that uses a strategy and the usual one, with more and more steps, and at most
`more` times. -/
def attemptBoth (strategy : Game.Strategy) (p : Problem) (limit share : Nat) :
    (more : Nat) → Traced Claim
  | 0 => attempt p true limit
  | more + 1 => do
    match ← attemptWith strategy p (min limit (4 * share)) with
    | .unknown _ =>
      if 4 * share ≥ limit then attempt p true limit
      else match ← attempt p true share with
        | .unknown _ => attemptBoth strategy p limit (8 * share) more
        | claim => return claim
    | claim => return claim

/-- Take turns between the game for a problem and the usual search, with more and more steps. The game goes
on where it was, and the search starts again. -/
def attemptMatch (m : Game.Match) (p : Problem) (limit : Nat) (share : Nat := 2000000) :
    (more : Nat := 12) → Traced Claim
  | 0 => attempt p true limit
  | more + 1 => do
    let before := m.player.work
    let m := m.run (min limit share)
    let winner := match m.winner with
      | some true => "sat"
      | some false => "unsat"
      | none => "none"
    tell {
      part := "game", words := [("winner", winner), ("rules", toString m.rules.size)]
      counts := [("steps", m.player.work - before)] }
    match m.winner with
    | some holds => attemptBoth (m.strategy holds) p limit share (more + 1)
    | none =>
      if m.stuck || share ≥ limit then attempt p true limit
      else match ← attempt p true share with
        | .unknown _ => attemptMatch m p limit (8 * share) more
        | claim => return claim

end Eremos.Cover
