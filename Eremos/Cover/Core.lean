import Eremos.Cover.Check

/-!
# The part of the search that is about Booleans

Most of what a search does is to pass on that a Boolean is true or false, so that has to take little
time. Here it does not allocate anything but the entries of the trail:

* A truth value is a byte. The domains say the same, for everything else that looks at them.
* A node with Booleans alone is one number, a `gate`.
* A member of a cover is a number, the *code* of a literal, and all covers are in one array.

`Core.run` applies the gates and covers until nothing follows for Booleans any more. What it finds out
about other terms is left for the rest of the search.

Nothing here is proven.
-/

namespace Eremos.Cover

/-- Why a domain was changed, if that was not the rule for a node or a cover. -/
inductive Why where
  | guess
  /-- It followed from equal terms. The links between these are only worked out for a conflict. They are
  the same later, because the path between two terms does not change while there is one. -/
  | goal (g : Goal)
  | reason (r : Reason)
deriving Inhabited

/-- The code of a reason, or `0` if it has none. These are most of the reasons, and as numbers they take
no memory of their own. -/
def codeOfReason : Reason → Nat
  | .node i => 2 * i + 1
  | .cover j => 2 * j + 2
  | _ => 0

/-- One change of a term's domain. -/
structure Entry where
  term : Nat
  /-- The domain before. -/
  old : Dom
  /-- The previous entry for the term plus one, or `0`. -/
  previous : Nat
  /-- The code of the reason, or `0`. Then `why` says it. -/
  code : Nat
  why : Why := .guess
  level : Nat
  /-- What it follows from holds at this level already. That can be lower than `level` if it was not
  looked at there. It is at least that of the previous entry. -/
  basis : Nat
deriving Inhabited

/-- The reason for a change, if the links that show it do not have to be worked out. -/
def Entry.reason (e : Entry) : Option Reason :=
  if e.code == 0 then match e.why with
    | .reason r => some r
    | _ => none
  else if e.code % 2 == 1 then some (.node (e.code / 2)) else some (.cover (e.code / 2 - 1))

/-! ## Truth values -/

/-- The bytes for truth values. `isOpen` is for a Boolean without one, and `isOther` for a term that is not
a Boolean. -/
@[inline] def isFalse : UInt8 := 0
@[inline] def isTrue : UInt8 := 1
@[inline] def isOpen : UInt8 := 2
@[inline] def isOther : UInt8 := 3

def trueDom : Dom := .bool true
def falseDom : Dom := .bool false

/-- What a domain says of a Boolean. -/
@[inline] def truthOf (d : Dom) : UInt8 := match d with
  | .num ⟨some l, some h⟩ _ => if l == h then (if l == 0 then 0 else 1) else 2
  | _ => 2

/-! ## Codes of literals

The code `2 * t + 1` says that `t` is true, and `2 * t` that it is false. The codes from `general` on
stand for members of covers that are about other domains. (Numbers from `2 ^ 32` on would be slow, since
they are not part of the program's code.) -/

def general : Nat := 2 ^ 30

/-- The code for a member of a cover, if it says that a Boolean has some value. -/
def codeOf? (truth : ByteArray) (l : Nat × Dom) : Option Nat :=
  let (t, d) := l
  if truth.get! t == isOther then none
  else match d.has 0, d.has 1 with
    | true, false => some (2 * t)
    | false, true => some (2 * t + 1)
    | _, _ => none

/-! ## Gates -/

/-- The most nodes for which there are gates. -/
def maxGates : Nat := 2 ^ 20

/-- The node `i` with Booleans alone, as a number: the operator is in the lowest three
bits, and the arguments follow. For comparisons of integers it is `6`, for other nodes that a rule is about
`7`, and else `0`. -/
def gateOf (isBool : Nat → Bool) (quiet : Bool) (i : Nat) (n : Node) (isInt : Nat → Bool := fun _ => false) :
    Nat :=
  let pack (kind a b c : Nat) : Nat :=
    if i < maxGates && a < maxGates && b < maxGates && c < maxGates then
      kind + 8 * (a + maxGates * (b + maxGates * c))
    else 7
  match n.op, n.args with
  | .not, [a] => pack 1 a 0 0
  | .and, [a, b] => pack 2 a b 0
  | .or, [a, b] => pack 3 a b 0
  | .eq, [a, b] => if isBool a then pack 4 a b 0 else if isInt a then pack 6 a b 1 else 7
  | .le, [a, b] => pack 6 a b 0
  | .ite, [c, a, b] => if isBool a then pack 5 a b c else 7
  | _, _ => if quiet then 0 else 7

namespace Gate

@[inline] def kind (g : Nat) : Nat := g &&& 7
@[inline] def first (g : Nat) : Nat := (g >>> 3) &&& 0xfffff
@[inline] def second (g : Nat) : Nat := (g >>> 23) &&& 0xfffff
@[inline] def third (g : Nat) : Nat := g >>> 43

/-- Whether it only has Booleans. -/
@[inline] def isPlain (g : Nat) : Bool := let k := kind g; k != 0 && k < 6

/-- Whether a rule is about it that is also about other terms. -/
@[inline] def isGeneral (g : Nat) : Bool := 6 ≤ kind g

/-- No literals, or up to two of them, as one number. -/
@[inline] def one (t : Nat) (b : Bool) : Nat := 2 * t + (if b then 2 else 1)
@[inline] def two (l m : Nat) : Nat := l + 16777216 * m
@[inline] def low (r : Nat) : Nat := r &&& 0xffffff
@[inline] def high (r : Nat) : Nat := r >>> 24

/-- What the node `i` implies about its arguments and itself. Nothing that is known already is
returned. For `and`, `unit` is `1`, and for `or` it is `0`. -/
@[inline] def connect (r x y unit : UInt8) (i a b : Nat) : Nat :=
  let zero := 1 - unit
  if x == zero || y == zero then if r == zero then 0 else one i (zero == 1)
  else if r == unit then
    if x == unit then if y == unit then 0 else one b (unit == 1)
    else if y == unit then one a (unit == 1) else two (one a (unit == 1)) (one b (unit == 1))
  else if x == unit then if y == unit then one i (unit == 1)
    else if r == zero then one b (zero == 1) else 0
  else if r == zero && y == unit then one a (zero == 1) else 0

/-- What a gate implies, for the node `i`. -/
@[inline] def step (truth : ByteArray) (i g : Nat) : Nat :=
  let k := kind g
  let r := truth.get! i
  let a := first g
  let x := truth.get! a
  if k == 2 then connect r x (truth.get! (second g)) 1 i a (second g)
  else if k == 3 then connect r x (truth.get! (second g)) 0 i a (second g)
  else if k == 1 then
    if r == 2 then if x == 2 then 0 else one i (x == 0)
    else if x == 1 - r then 0 else one a (r == 0)
  else
    let b := second g
    let y := truth.get! b
    if k == 4 then
      if r == 2 then if x == 2 || y == 2 then 0 else one i (x == y)
      else if x == 2 then if y == 2 then 0 else one a ((r == 1) == (y == 1))
      else if y == 2 || (r == 1) != (x == y) then one b ((r == 1) == (x == 1)) else 0
    else
      let c := third g
      let t := truth.get! c
      if t == 1 then if r == x then 0 else if x == 2 then one a (r == 1) else one i (x == 1)
      else if t == 0 then if r == y then 0 else if y == 2 then one b (r == 1) else one i (y == 1)
      else if r == 2 then if x == y && x != 2 then one i (x == 1) else 0
      else if x == 1 - r then one c false
      else if y == 1 - r then one c true
      else 0

/-- Whether `I ≤ J` implies nothing that is new. -/
@[inline] def below (I J : Itv) : Bool :=
  (match J.hi, I.hi with
    | none, _ => true
    | some _, none => false
    | some h, some k => k ≤ h) &&
  match I.lo, J.lo with
    | none, _ => true
    | some _, none => false
    | some l, some k => l ≤ k

/-- Whether `I < J` implies nothing that is new. -/
@[inline] def strictlyBelow (I J : Itv) : Bool :=
  (match J.hi, I.hi with
    | none, _ => true
    | some _, none => false
    | some h, some k => k < h) &&
  match I.lo, J.lo with
    | none, _ => true
    | some _, none => false
    | some l, some k => l < k

/-- Whether every number in `I` is less than those in `J`. -/
@[inline] def precedes (I J : Itv) : Bool := match I.hi, J.lo with
  | some h, some l => h < l
  | _, _ => false

/-- Whether an interval has an end at the only number in the other one. -/
@[inline] def touches (I J : Itv) : Bool := match I.lo, I.hi with
  | some l, some h => l == h && (J.lo == some l || J.hi == some l)
  | _, _ => false

/-- Whether the rule for `x = y` or `x ≤ y` says nothing that is new, if it has the value `r`. The rule itself is
`impliedByOp`. It takes much longer, and most often there is nothing. -/
def isSettled (r : UInt8) (isEq : Bool) (x y : Dom) : Bool := match x, y with
  | .num I _, .num J _ =>
    if isEq then
      if r == 2 then !precedes I J && !precedes J I && !(touches I J && touches J I)
      else if r == 1 then I.lo == J.lo && I.hi == J.hi
      else !touches I J && !touches J I
    else if r == 2 then !precedes J I && !(match I.hi, J.lo with
      | some h, some l => h ≤ l
      | _, _ => false)
    else if r == 1 then below I J
    else strictlyBelow J I
  | _, _ => false

end Gate

/-- What the core uses of the graph. -/
structure Gates where
  /-- For each node, see `gateOf`. -/
  gates : Array Nat := #[]
  /-- The nodes with a rule that each node is an argument of. -/
  users : Array (Array Nat) := #[]
deriving Inhabited

/-! ## The state -/

/-- Why the core stopped. -/
inductive Clash where
  | none
  /-- All members of the cover with this place are ruled out. -/
  | cover (o : Nat)
  /-- The rule for the node `i` implies the literal with this code, and the other one holds. -/
  | gate (i l : Nat)
deriving Inhabited

structure Core where
  doms : Array Dom := #[]
  /-- The domains at level `0`. -/
  root : Array Dom := #[]
  /-- The truth value of each node. -/
  truth : ByteArray := .empty
  /-- The last entry for each term plus one, or `0`. -/
  last : Array Nat := #[]
  trail : Array Entry := #[]
  /-- The entries before this one have been followed. -/
  head : Nat := 0
  /-- The length of the trail at the start of each level above `0`. -/
  levels : Array Nat := #[]
  /-- The covers: the number and the size of each one, and then the codes of its members. The first two
  members are watched. -/
  lits : Array Nat := #[]
  /-- The place of the first member of each cover. -/
  starts : Array Nat := #[]
  /-- The members with the codes from `general` on. -/
  generals : Array (Nat × Dom) := #[]
  /-- For each code of a Boolean, the covers to look at when it is ruled out: the place of each one, and
  the code of another member. If that holds, there is nothing to do. -/
  watches : Array (Array Nat) := #[]
  /-- For each other term, the covers to look at when one of their members is ruled out: the place of
  each one, and the code of the member. -/
  others : Array (Array Nat) := #[]
  /-- The numbers of covers that were added, or that have to be looked at again. -/
  again : Array Nat := #[]
  /-- The places of covers that imply something about a term that is not a Boolean. -/
  implied : Array Nat := #[]
  /-- Terms whose covers in `others` have to be looked at. -/
  terms : Array Nat := #[]
  /-- Nodes whose rules have to be applied. -/
  nodes : Array Nat := #[]
  waiting : Array Bool := #[]
  /-- What is deduced may follow from what held before the last guess. -/
  late : Bool := false
  steps : Array Step := #[]
  /-- How much was looked at. -/
  work : Nat := 0
  clash : Clash := .none
deriving Inhabited

namespace Core

/-- The member of a cover with this code. -/
@[inline] def member (c : Core) (l : Nat) : Nat × Dom :=
  if l < general then (l / 2, if l % 2 == 1 then trueDom else falseDom) else c.generals[l - general]!

@[inline] def isExcluded (c : Core) (l : Nat) : Bool :=
  if l < general then c.truth.get! (l / 2) == (if l % 2 == 1 then 0 else 1)
  else let (t, d) := c.generals[l - general]!; c.doms[t]!.disjoint d

@[inline] def holds (c : Core) (l : Nat) : Bool :=
  if l < general then c.truth.get! (l / 2) == (if l % 2 == 1 then 1 else 0)
  else let (t, d) := c.generals[l - general]!; c.doms[t]!.subset d

/-- The domain of a term before entry `i`, and the last entry for it before then plus one. -/
partial def before (c : Core) (t i : Nat) : Dom × Nat :=
  go c.doms[t]! c.last[t]!
where
  go (d : Dom) (e : Nat) : Dom × Nat :=
    if e > i then
      let entry := c.trail[e - 1]!
      go entry.old entry.previous
    else (d, e)

/-- The basis of the last entry for a term, or `0`. -/
@[inline] def basisAt (c : Core) (t : Nat) : Nat := match c.last[t]! with
  | 0 => 0
  | e + 1 => c.trail[e]!.basis

/-- What rules out the member of a cover with this code, before the entry `e`. For a Boolean, this is its
value. -/
def negated (c : Core) (l : Nat) (e : Nat) : Nat × Dom :=
  if l < general then (l / 2, if l % 2 == 1 then falseDom else trueDom)
  else let (t, d) := c.generals[l - general]!; (t, (c.before t e).1.complement d)

/-- The highest basis of the members of a cover but the first. -/
def basisOfCover (c : Core) (o : Nat) : Nat := Id.run do
  let mut n := 0
  for k in [1:c.lits[o - 1]!] do
    let l := c.lits[o + k]!
    n := max n (c.basisAt (if l < general then l / 2 else c.generals[l - general]!.1))
  return n

/-- The highest basis of a gate and its arguments, but not that of `t`. -/
def basisOfGate (c : Core) (i g t : Nat) : Nat :=
  let at_ (u : Nat) : Nat := if u == t then 0 else c.basisAt u
  let n := max (at_ i) (at_ (Gate.first g))
  let k := Gate.kind g
  if k == 1 then n
  else
    let n := max n (at_ (Gate.second g))
    if k == 5 then max n (at_ (Gate.third g)) else n

/-- Give a Boolean a value that it does not have yet. -/
def set (c : Core) (t : Nat) (b : Bool) (code : Nat) (why : Why) (basis : Nat) : Core :=
  let level := c.levels.size
  let d := if b then trueDom else falseDom
  let size := c.trail.size
  let entry := { term := t, old := c.doms[t]!, previous := c.last[t]!, code, why, level, basis }
  let c := if level == 0 then { c with root := c.root.set! t d } else c
  { c with
    trail := c.trail.push entry
    last := c.last.set! t (size + 1)
    doms := c.doms.set! t d
    truth := c.truth.set! t (if b then 1 else 0) }

/-- Take note of a deduction at level `0`, where the checker has to follow. -/
@[inline] def record (c : Core) (r : Unit → Reason) : Core :=
  if c.levels.isEmpty then { c with steps := c.steps.push (.shrink (r ())) } else c

/-- Take note of a node whose rule has to be applied. -/
@[inline] def wait (c : Core) (i : Nat) : Core :=
  if c.waiting[i]! then c
  else { c with nodes := c.nodes.push i, waiting := c.waiting.set! i true }

/-- What a literal implies that follows from the gate of the node `i`. -/
@[inline] def imply (c : Core) (i g l : Nat) : Core :=
  -- `Gate.one` adds one to the code.
  let l := l - 1
  let t := l / 2
  let x := c.truth.get! t
  if x == 2 then
    let basis := if c.late then c.basisOfGate i g t else c.levels.size
    (c.record fun _ => .node i).set t (l % 2 == 1) (2 * i + 1) .guess basis
  else if x == (if l % 2 == 1 then 1 else 0) then c
  else { c with clash := .gate i l }

@[inline] def isStopped (c : Core) : Bool := match c.clash with
  | .none => false
  | _ => true

/-- Apply the gate of the node `i`. -/
@[inline] def visitGate (c : Core) (i g : Nat) : Core :=
  let r := Gate.step c.truth i g
  if r == 0 then c
  else
    let c := c.imply i g (Gate.low r)
    let m := Gate.high r
    if m == 0 || c.isStopped then c else c.imply i g m

/-- Look at the nodes that a Boolean is an argument of, from the one with this index on. -/
@[specialize] partial def visitUsers (gs : Gates) (users : Array Nat) (k : Nat) (c : Core) : Core :=
  if h : k < users.size then
    if c.isStopped then c
    else
      let u := users[k]
      let g := gs.gates[u]!
      visitUsers gs users (k + 1) (if Gate.isGeneral g then c.wait u else c.visitGate u g)
  else c

/-- The place of a member from `k` on that is not ruled out, or `stop` if there is none. -/
partial def findOpen (c : Core) (k stop : Nat) : Nat :=
  if k < stop then if c.isExcluded c.lits[k]! then c.findOpen (k + 1) stop else k else stop

/-- Watch the cover at `o` for one of its members too, with the code `l`. `other` is another member. -/
@[inline] def watch (c : Core) (o l other : Nat) : Core :=
  if l < general then { c with watches := c.watches.modify l fun ws => (ws.push o).push other }
  else
    let t := c.generals[l - general]!.1
    { c with others := c.others.modify t fun ws => (ws.push o).push l }

/-- All members of the cover at `o` but the first are ruled out. -/
@[inline] def implyFirst (c : Core) (o first : Nat) : Core :=
  if c.isExcluded first then { c with clash := .cover o }
  else if first < general then
    let basis := if c.late then c.basisOfCover o else c.levels.size
    let j := c.lits[o - 2]!
    (c.record fun _ => .cover j).set (first / 2) (first % 2 == 1) (2 * j + 2) .guess basis
  else { c with implied := c.implied.push o }

/-- Look at the cover at `o`, whose member `l` is ruled out. Returns the code of a member for the list of
watches, or `none` if it is not watched for `l` any more. -/
@[inline] def visitCover (c : Core) (o l : Nat) : Option Nat × Core :=
  let l0 := c.lits[o]!
  let first := if l0 == l then c.lits[o + 1]! else l0
  let c := if l0 == l then { c with lits := (c.lits.set! o first).set! (o + 1) l } else c
  -- It can still be on the list from before `lookAt`.
  if c.lits[o + 1]! != l then (none, c)
  else if c.holds first then (some first, c)
  else
    let stop := o + c.lits[o - 1]!
    let k := c.findOpen (o + 2) stop
    if k < stop then
      let m := c.lits[k]!
      let c := { c with lits := (c.lits.set! (o + 1) m).set! k l }
      (none, c.watch o m first)
    else (some first, c.implyFirst o first)

/-- Exchange a member of the cover at `o` with one that comes later, at the place `k`. -/
@[inline] def exchange (c : Core) (o j k : Nat) : Core :=
  if j == k then c
  else
    let (l, m) := (c.lits[j]!, c.lits[k]!)
    let c := { c with lits := (c.lits.set! j m).set! k l }
    if k ≥ o + 2 then c.watch o m l else c

/-- Look at the cover at `o`, in the current cell. Members that are not ruled out come first, and are
watched. -/
def lookAt (c : Core) (o : Nat) : Core :=
  let stop := o + c.lits[o - 1]!
  let k := c.findOpen o stop
  if k == stop then { c with clash := .cover o }
  else
    let c := c.exchange o o k
    let first := c.lits[o]!
    let m := c.findOpen (o + 1) stop
    if m < stop then c.exchange o (o + 1) m
    else if c.holds first then c
    else c.implyFirst o first

/-- Look at the covers for the code `l`, which is ruled out. The list `ws` is that of its watches: what
is before `j` is kept, and what is from `k` on has not been looked at. -/
partial def visitWatches (l : Nat) (ws : Array Nat) (j k : Nat) (c : Core) : Core :=
  if k < ws.size then
    let o := ws[k]!
    let m := ws[k + 1]!
    if c.isStopped || (m < general && c.truth.get! (m / 2) == (if m % 2 == 1 then 1 else 0)) then
      visitWatches l ((ws.set! j o).set! (j + 1) m) (j + 2) (k + 2) c
    else match c.visitCover o l with
      | (some m, c) => visitWatches l ((ws.set! j o).set! (j + 1) m) (j + 2) (k + 2) c
      | (none, c) => visitWatches l ws j (k + 2) c
  else { c with watches := c.watches.set! l (ws.shrink j) }

/-- Look at the covers for a code that is ruled out. -/
@[inline] def visitCode (c : Core) (l : Nat) : Core :=
  let (ws, watches) := c.watches.swapAt! l #[]
  visitWatches l ws 0 0 { c with watches, work := c.work + ws.size / 2 + 1 }

/-- The same for the covers in `others`, for a term that is not a Boolean. -/
partial def visitOthers (t : Nat) (ws : Array Nat) (j k : Nat) (c : Core) : Core :=
  if k < ws.size then
    let o := ws[k]!
    let l := ws[k + 1]!
    if c.isStopped || !c.isExcluded l then
      visitOthers t ((ws.set! j o).set! (j + 1) l) (j + 2) (k + 2) c
    else match c.visitCover o l with
      | (some _, c) => visitOthers t ((ws.set! j o).set! (j + 1) l) (j + 2) (k + 2) c
      | (none, c) => visitOthers t ws j (k + 2) c
  -- A cover can have been added to the list for another member that is about the same term.
  else { c with others := c.others.modify t fun new => ws.shrink j ++ new }

/-- Look at the covers of a term that is not a Boolean. -/
def visitTerm (c : Core) (t : Nat) : Core :=
  let (ws, others) := c.others.swapAt! t #[]
  visitOthers t ws 0 0 { c with others, work := c.work + ws.size / 2 + 1 }

/-- Take the comparisons from the end of `nodes` that say nothing new. -/
partial def skim (gs : Gates) (c : Core) : Core := match c.nodes.back? with
  | none => c
  | some i =>
    let g := gs.gates[i]!
    if Gate.kind g == 6 &&
        Gate.isSettled (c.truth.get! i) (Gate.third g == 1) c.doms[Gate.first g]! c.doms[Gate.second g]! then
      skim gs { c with nodes := c.nodes.pop, waiting := c.waiting.set! i false, work := c.work + 1 }
    else c

/-- Apply the gates and the covers to what is new on the trail, until nothing follows for Booleans. -/
partial def run (gs : Gates) (c : Core) : Core :=
  if c.isStopped then c
  else if let some j := c.again.back? then
    let c := { c with again := c.again.pop }
    run gs (c.lookAt c.starts[j]!)
  else if h : c.head < c.trail.size then
    let t := c.trail[c.head].term
    let c := { c with head := c.head + 1 }
    let x := c.truth.get! t
    if x == isOther then run gs c
    else
      let g := gs.gates[t]!
      let c := if Gate.isPlain g then c.visitGate t g else if Gate.isGeneral g then c.wait t else c
      let c := visitUsers gs gs.users[t]! 0 c
      run gs (if c.isStopped then c else c.visitCode (2 * t + (if x == 1 then 0 else 1)))
  else skim gs c

/-- Add a cover. It has to be looked at. -/
def add (c : Core) (cover : List (Nat × Dom)) : Core := Id.run do
  let j := c.starts.size
  let mut c := { c with lits := (c.lits.push j).push cover.length }
  let o := c.lits.size
  c := { c with starts := c.starts.push o }
  for (t, d) in cover do
    match codeOf? c.truth (t, d) with
    | some l => c := { c with lits := c.lits.push l }
    | none =>
      let l := general + c.generals.size
      c := { c with generals := c.generals.push (t, d), lits := c.lits.push l }
  if cover.length < 2 then return c
  let (l, m) := (c.lits[o]!, c.lits[o + 1]!)
  return (c.watch o l m).watch o m l

/-- What a gate needs to imply the value `v` of `t` before the place `e` of the trail: up to two terms,
each plus one. -/
def explainGate (c : Core) (i g t : Nat) (v : UInt8) (e : Nat) : Nat :=
  -- Whether a term had a value before.
  let early (u : Nat) : Bool := c.last[u]! ≤ e
  let both (a b : Nat) : Nat := Gate.two (a + 1) (b + 1)
  let a := Gate.first g
  let b := Gate.second g
  let k := Gate.kind g
  if k == 1 then (if t == i then a else i) + 1
  else if k == 2 || k == 3 then
    let unit := if k == 2 then isTrue else isFalse
    if t == i then
      if v == unit then both a b
      else
        let isReason (u : Nat) : Bool := c.truth.get! u == 1 - unit && early u
        if isReason a && !(isReason b && c.last[b]! < c.last[a]!) then a + 1 else b + 1
    else if v == unit then i + 1
    else both i (if t == a then b else a)
  else if k == 4 then if t == i then both a b else both i (if t == a then b else a)
  else
    let s := Gate.third g
    if t == i then
      let x := c.truth.get! s
      if x != 2 && early s then both s (if x == 1 then a else b) else both a b
    else if t == s then both i (if v == 1 then b else a)
    else both i s

/-- Undo what is on the trail from the length `start` on. `phase` keeps the values of Booleans, and `split`
is applied to those. -/
@[specialize] partial def unwind {α : Type} (split : Nat → α → α) (start : Nat) (c : Core) (phase : Array Bool)
    (a : α) : Core × Array Bool × α :=
  if c.trail.size ≤ start then ({ c with head := start, late := true }, phase, a)
  else
    let { term := t, old, previous, .. } := c.trail.back!
    let x := c.truth.get! t
    let c := { c with
      trail := c.trail.pop, doms := c.doms.set! t old, last := c.last.set! t previous }
    if x == isOther then unwind split start c phase a
    else unwind split start { c with truth := c.truth.set! t isOpen } (phase.set! t (x == isTrue)) (split t a)

/-- `explainGate` as facts. -/
def gateFacts (c : Core) (i g t : Nat) (v : UInt8) (e : Nat) : List (Nat × Dom) :=
  let r := c.explainGate i g t v e
  let fact (u : Nat) : Nat × Dom := (u - 1, if c.truth.get! (u - 1) == isTrue then trueDom else falseDom)
  let second := Gate.high r
  fact (Gate.low r) :: if second == 0 then [] else [fact second]

/-- What rules out the members of the cover at `o` before the entry `e`, from the one with the index `k`
on. -/
def coverFacts (c : Core) (o k e : Nat) : List (Nat × Dom) :=
  (List.range' k (c.lits[o - 1]! - k)).map fun k => c.negated c.lits[o + k]! e

end Core

end Eremos.Cover
