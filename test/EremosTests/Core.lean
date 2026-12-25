import Eremos.Cover.Classes
import Eremos.Cover.Heap

/-! Tests for the part of the search that is about Booleans, and for what makes the rest fast. The rules that the checker uses say what a
gate has to imply. -/

namespace Eremos.Cover.CoreTests

/-! ## Gates -/

/-- The Booleans `a`, `b` and `c` are the nodes `0` to `2`, and the gate is the node `3`. -/
def gates : List Node := [⟨.not, [0]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.eq, [0, 1]⟩, ⟨.ite, [2, 0, 1]⟩,
  ⟨.and, [0, 0]⟩, ⟨.eq, [1, 1]⟩, ⟨.ite, [0, 0, 1]⟩, ⟨.ite, [1, 0, 1]⟩, ⟨.ite, [2, 1, 1]⟩]

/-- What is known of a Boolean. -/
def domOf (x : UInt8) : Dom := if x == isOpen then .num ⟨some 0, some 1⟩ else .bool (x == isTrue)

/-- All ways to know the values of some of the nodes. -/
def cases : List (List UInt8) :=
  let values : List UInt8 := [isFalse, isTrue, isOpen]
  values.flatMap fun a => values.flatMap fun b => values.flatMap fun c => values.map fun r => [a, b, c, r]

/-- What the rule says about the nodes, if they have these domains, without what is known. -/
def fromRule (n : Node) (doms : List Dom) : List (Nat × Bool) :=
  let get (t : Nat) : Dom := doms.getD t .any
  ((implied get 3 n).filter fun (t, d) => !(get t).subset d).map fun (t, d) => (t, d.has 1)

/-- What the gate says. -/
def fromGate (n : Node) (values : List UInt8) : List (Nat × Bool) :=
  let r := Gate.step (.mk values.toArray) 3 (gateOf (fun _ => true) false 3 n)
  ([Gate.low r, Gate.high r].filter (· != 0)).map fun l => ((l - 1) / 2, l % 2 == 0)

/-- Whether something contradicts what is known. -/
def isClash (values : List UInt8) (l : Nat × Bool) : Bool := values[l.1]! != isOpen

/-- The gate says that there is a contradiction, at the latest when it has been applied `k` times. -/
def refutes (n : Node) (values : List UInt8) : Nat → Bool
  | 0 => false
  | k + 1 =>
    let new := fromGate n values
    new.any (isClash values) || !new.isEmpty &&
      refutes n (new.foldl (fun values (t, b) => values.set t (if b then 1 else 0)) values) k

/-- The gate says the same as the rule, or that there is a contradiction if the rule does. -/
def agrees (n : Node) (values : List UInt8) : Bool :=
  let (rule, gate) := (fromRule n (values.map domOf), fromGate n values)
  if rule.any (isClash values) then refutes n values 2
  else rule.all gate.contains && gate.all rule.contains

/-- What explains a deduction is enough for the rule to imply it. -/
def isExplained (n : Node) (values : List UInt8) : Bool :=
  let g := gateOf (fun _ => true) false 3 n
  let c : Core := {
    doms := (values.map domOf).toArray, truth := .mk values.toArray, last := #[0, 0, 0, 0] }
  (fromGate n values).all fun (t, b) =>
    let facts := c.gateFacts 3 g t (if b then 1 else 0) 0
    let known := (List.range 4).map fun u =>
      facts.foldl (fun d (v, fact) => if u == v then d.meet fact else d) (domOf isOpen)
    (fromRule n known).contains (t, b)

#guard gates.all fun n => cases.all (agrees n)
#guard gates.all fun n => cases.all (isExplained n)
-- Other nodes have no gate, and those that no rule is about are left out.
#guard gateOf (fun _ => true) false 3 ⟨.distinct, [0, 1]⟩ == 7
#guard gateOf (fun _ => false) false 3 ⟨.eq, [0, 1]⟩ == 7
#guard gateOf (fun _ => true) true 3 ⟨.const "a" .bool, []⟩ == 0
#guard gateOf (fun _ => true) false (2 ^ 20) ⟨.and, [0, 1]⟩ == 7

/-! ## Covers -/

/-- The Booleans `0` to `3` and the integer `4`, without any gates. -/
def start : Core := {
  doms := #[domOf 2, domOf 2, domOf 2, domOf 2, .num .top], root := Array.replicate 5 .any
  truth := .mk #[2, 2, 2, 2, isOther], last := Array.replicate 5 0
  watches := Array.replicate 10 #[], others := Array.replicate 5 #[], waiting := Array.replicate 5 false }

def noGates : Gates := { gates := Array.replicate 5 0, users := Array.replicate 5 #[] }

/-- Add covers, assume that some Booleans have values, one level for each, and look at what follows. -/
def after (covers : List Cover) (assumed : List (Nat × Bool)) : Core :=
  let c := covers.foldl (fun c cover => { c.add cover with again := c.again.push c.starts.size }) start
  assumed.foldl (init := c.run noGates) fun c (t, b) =>
    if c.isStopped then c
    else ({ c with levels := c.levels.push c.trail.size }.set t b 0 .guess c.levels.size).run noGates

def yes (t : Nat) : Nat × Dom := (t, .bool true)
def no (t : Nat) : Nat × Dom := (t, .bool false)

#guard ((after [[yes 0, yes 1, yes 2, yes 3]] [(1, false), (0, false), (3, false)]).truth.get! 2) == isTrue
#guard ((after [[yes 0, yes 1, yes 2, yes 3]] [(1, false), (0, false)]).truth.get! 2) == isOpen
-- What follows has consequences too.
#guard ((after [[yes 0, yes 1], [no 1, yes 2], [no 2, no 0, yes 3]] [(0, false)]).truth.get! 2) == isTrue
#guard ((after [[no 2, no 0, yes 3], [no 0, yes 1], [no 1, yes 2]] [(0, true)]).truth.get! 3) == isTrue
#guard (after [[yes 0, yes 1], [yes 0, no 1]] [(0, false)]).isStopped
#guard !(after [[yes 0, yes 1], [yes 0, no 1]] [(0, true)]).isStopped
-- Covers with one member, and with none.
#guard ((after [[no 3], [yes 3, yes 1]] []).truth.get! 1) == isTrue
#guard (after [[]] []).isStopped
-- A member about an integer is watched like the others. What it says is left for the rest.
#guard (after [[yes 0, (4, .num (.atLeast 7)), yes 1]] [(0, false), (1, false)]).implied.size == 1
#guard (after [[yes 0, (4, .num (.atLeast 7)), yes 1]] [(0, false), (1, true)]).implied.isEmpty

/-! ## Queues and shapes -/

/-- The numbers of a list in the order in which a queue gives them. -/
def sorted (l : List Nat) : List Nat :=
  ((List.range l.length).foldl (init := (l.foldl Queue.insert {}, [])) fun (q, found) _ =>
    (q.pop, q.max?.toList ++ found)).2

#guard sorted [5, 3, 9, 1, 7, 7, 0, 8, 2] == [0, 1, 2, 3, 5, 7, 7, 8, 9]
#guard ({} : Queue).pop.max? == none

#guard let n := shapeOf ⟨.eq, [4, 0]⟩
  (Shape.first n, Shape.second n, Shape.hasSecond n, Shape.isUnordered n, Shape.isEquation n) ==
    (4, 0, true, true, true)
#guard let n := shapeOf ⟨.not, [0]⟩
  (Shape.first n, Shape.hasSecond n, Shape.isUnordered n, Shape.isEquation n) == (0, false, false, false)
#guard shapeOf ⟨.eq, [2 ^ 20, 0]⟩ == 0
-- Different functions or classes have different keys.
#guard (Key.of? 3 1 0).map (·.code) != (Key.of? 3 0 1).map (·.code)
#guard (Key.of? 3 (2 ^ 20) 0).isNone

end Eremos.Cover.CoreTests
