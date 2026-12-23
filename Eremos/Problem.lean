/-!
# Problems

A problem is a list of assertions over a shared graph of terms. The graph is an
array of nodes in which each node refers to earlier ones by index, so a term that
occurs many times is stored once.

Anything computed for every term, such as its sort, its value or bounds on it, is
one pass over the array: `Problem.fold`. The meaning of a problem in Logos is such
a pass too (`verification/EremosProofs/Meaning.lean`).

The operators are few on purpose, because every engine must handle each of them.
The reader expresses the others through these.
-/

namespace Eremos

/-- The sort of a term. -/
inductive Srt where
  | bool
  | int
deriving DecidableEq, Repr, Hashable, Inhabited

/-- The value of a term. -/
inductive Val where
  | bool (b : Bool)
  | int (n : Int)
deriving DecidableEq, Repr, Inhabited

namespace Val

def srt : Val → Srt
  | bool _ => .bool
  | int _ => .int

/-- The value as a Boolean, and `false` if it is not one. -/
def asBool : Val → Bool
  | bool b => b
  | int _ => false

/-- The value as an integer, and `0` if it is not one. -/
def asInt : Val → Int
  | bool _ => 0
  | int n => n

end Val

/-- One operator applied to earlier nodes, which it names by their index. -/
inductive Node where
  /-- A declared constant. -/
  | const (srt : Srt) (name : String)
  | bool (b : Bool)
  | int (n : Int)
  | not (a : Nat)
  | and (a b : Nat)
  | or (a b : Nat)
  /-- Equality of two terms of the same sort. -/
  | eq (a b : Nat)
  | ite (c a b : Nat)
  | add (a b : Nat)
  | mul (a b : Nat)
  | le (a b : Nat)
  /-- Division by a literal other than `0`, rounded as in SMT-LIB. -/
  | div (a : Nat) (k : Int)
  /-- The remainder of `div`, which is never negative. -/
  | mod (a : Nat) (k : Int)
deriving DecidableEq, Repr, Hashable, Inhabited

/-- The nodes that a node refers to. -/
def Node.children : Node → List Nat
  | .const _ _ | .bool _ | .int _ => []
  | .not a | .div a _ | .mod a _ => [a]
  | .and a b | .or a b | .eq a b | .add a b | .mul a b | .le a b => [a, b]
  | .ite c a b => [c, a, b]

structure Problem where
  nodes : Array Node := #[]
  /-- The indices of the asserted terms. -/
  asserts : Array Nat := #[]
deriving Repr, Inhabited

namespace Problem

/-- Compute something for every node, in order. `step` gets a function that looks
up what was computed for an earlier node. It returns `default` for a node that is
not earlier. -/
@[specialize] def fold {α : Type u} [Inhabited α] (p : Problem) (step : (Nat → α) → Node → α) :
    Array α :=
  p.nodes.foldl (init := Array.mkEmpty p.nodes.size) fun done n =>
    done.push (step (fun i => done.getD i default) n)

end Problem

/-! ## Sorts -/

/-- The sort of a node given the sorts of earlier nodes, or `none` if the node is
ill-sorted. -/
def Node.sort (get : Nat → Option Srt) : Node → Option Srt
  | .const s _ => some s
  | .bool _ => some .bool
  | .int _ => some .int
  | .not a => if get a = some .bool then some .bool else none
  | .and a b | .or a b =>
    if get a = some .bool ∧ get b = some .bool then some .bool else none
  | .eq a b => if get a = get b ∧ (get a).isSome then some .bool else none
  | .ite c a b => if get c = some .bool ∧ get a = get b then get a else none
  | .add a b | .mul a b =>
    if get a = some .int ∧ get b = some .int then some .int else none
  | .le a b => if get a = some .int ∧ get b = some .int then some .bool else none
  | .div a k | .mod a k => if get a = some .int ∧ k ≠ 0 then some .int else none

namespace Problem

def sorts (p : Problem) : Array (Option Srt) := p.fold Node.sort

/-- Every node is well-sorted, which includes that it refers only to earlier
nodes, and every assertion is a Boolean term. -/
def wellFormed (p : Problem) : Bool :=
  let sorts := p.sorts
  sorts.all (·.isSome) && p.asserts.all fun a => sorts.getD a none == some .bool

end Problem

/-! ## Values -/

/-- A value for every constant. Constants of different sorts are different, even
if they share a name. -/
structure Assignment where
  bool : String → Bool
  int : String → Int
deriving Inhabited

/-- The value of a node given the values of earlier nodes. -/
def Node.value (ρ : Assignment) (get : Nat → Val) : Node → Val
  | .const .bool s => .bool (ρ.bool s)
  | .const .int s => .int (ρ.int s)
  | .bool b => .bool b
  | .int n => .int n
  | .not a => .bool !(get a).asBool
  | .and a b => .bool ((get a).asBool && (get b).asBool)
  | .or a b => .bool ((get a).asBool || (get b).asBool)
  | .eq a b => .bool (get a == get b)
  | .ite c a b => if (get c).asBool then get a else get b
  | .add a b => .int ((get a).asInt + (get b).asInt)
  | .mul a b => .int ((get a).asInt * (get b).asInt)
  | .le a b => .bool ((get a).asInt ≤ (get b).asInt)
  | .div a k => .int ((get a).asInt / k)
  | .mod a k => .int ((get a).asInt % k)

namespace Problem

def values (p : Problem) (ρ : Assignment) : Array Val := p.fold (Node.value ρ)

/-- Every assertion is true under `ρ`. -/
def holds (p : Problem) (ρ : Assignment) : Bool :=
  let values := p.values ρ
  p.asserts.all fun a => (values.getD a default).asBool

end Problem

end Eremos
