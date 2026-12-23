import Std.Data.HashMap

/-!
# Problems

A problem is a list of assertions over a shared graph of terms. The graph is an
array of nodes. A node is an operator applied to earlier nodes, which it names by
their index, so a term that occurs many times is stored once.

Everything about an operator is a function of the operator and its arguments:

| | |
| --- | --- |
| `Op.sort` | the sort of the result, or `none` if the arguments have the wrong sorts |
| `Op.eval` | the value of the result, or `none` if it cannot be computed |
| `Op.toSmt` | what it means in Logos (`verification/EremosProofs/Meaning.lean`) |

The rest of the solver treats operators, sorts and values it does not know as
opaque, so that adding one does not mean changing every engine. A sort must
describe itself completely. The sort of a datatype has to contain its
constructors, as it does in Logos, and not refer to a table elsewhere.
-/

namespace Eremos

/-- The sort of a term. -/
inductive Srt where
  | bool
  | int
deriving DecidableEq, Repr, Hashable, Inhabited

/-- A value that can be computed with. A sort may have other values too: only some
real numbers have a finite description. So this is enough to describe a model that
was found, but **"no `Val` works" does not mean "unsatisfiable"**. -/
inductive Val where
  | bool (b : Bool)
  | int (n : Int)
deriving DecidableEq, Repr, Inhabited

def Val.srt : Val → Srt
  | bool _ => .bool
  | int _ => .int

/-- The value of a constant that a model does not mention, for sorts where there is
an obvious one. -/
def Srt.default : Srt → Option Val
  | .bool => some (.bool false)
  | .int => some (.int 0)

/-- Values for the constants of a problem. -/
structure Model where
  values : Std.HashMap (String × Srt) Val := {}
deriving Inhabited

/-- The value of a constant. Constants of different sorts are different, even if
they share a name. -/
def Model.get (m : Model) (name : String) (s : Srt) : Option Val :=
  match m.values[(name, s)]? with
  | some v => if v.srt = s then some v else none
  | none => s.default

def Model.set (m : Model) (name : String) (v : Val) : Model :=
  { values := m.values.insert (name, v.srt) v }

inductive Op where
  /-- A declared constant. -/
  | const (name : String) (srt : Srt)
  | bool (b : Bool)
  | int (n : Int)
  | not
  | and
  | or
  /-- Equality of two terms of the same sort, whatever it is. -/
  | eq
  | ite
  | add
  | mul
  | le
  /-- Division by a literal other than `0`, rounded as in SMT-LIB. -/
  | div (k : Int)
  /-- The remainder of `div`, which is never negative. -/
  | mod (k : Int)
deriving DecidableEq, Repr, Hashable, Inhabited

def Op.sort : Op → List Srt → Option Srt
  | .const _ s, [] => some s
  | .bool _, [] => some .bool
  | .int _, [] => some .int
  | .not, [.bool] => some .bool
  | .and, [.bool, .bool] => some .bool
  | .or, [.bool, .bool] => some .bool
  | .eq, [s, t] => if s = t then some .bool else none
  | .ite, [.bool, s, t] => if s = t then some s else none
  | .add, [.int, .int] => some .int
  | .mul, [.int, .int] => some .int
  | .le, [.int, .int] => some .bool
  | .div k, [.int] => if k = 0 then none else some .int
  | .mod k, [.int] => if k = 0 then none else some .int
  | _, _ => none

/-- The value of an application, given the constants and the arguments. `none` means
that this evaluator cannot tell, not that there is no value. -/
def Op.eval (m : Model) : Op → List Val → Option Val
  | .const x s, [] => m.get x s
  | .bool b, [] => some (.bool b)
  | .int n, [] => some (.int n)
  | .not, [.bool x] => some (.bool !x)
  | .and, [.bool x, .bool y] => some (.bool (x && y))
  | .or, [.bool x, .bool y] => some (.bool (x || y))
  | .eq, [u, v] => some (.bool (decide (u = v)))
  | .ite, [.bool c, u, v] => some (if c then u else v)
  | .add, [.int x, .int y] => some (.int (x + y))
  | .mul, [.int x, .int y] => some (.int (x * y))
  | .le, [.int x, .int y] => some (.bool (decide (x ≤ y)))
  | .div k, [.int x] => if k = 0 then none else some (.int (x / k))
  | .mod k, [.int x] => if k = 0 then none else some (.int (x % k))
  | _, _ => none

structure Node where
  op : Op
  /-- The indices of the arguments. -/
  args : List Nat := []
deriving DecidableEq, Repr, Hashable, Inhabited

structure Problem where
  nodes : Array Node := #[]
  /-- The indices of the asserted terms. -/
  asserts : Array Nat := #[]
deriving Repr, Inhabited

namespace Problem

/-- Compute something for every node, in order, from the operator and what was
computed for the arguments. For an argument that is not an earlier node, that is
`default`. -/
@[specialize] def fold {α : Type u} [Inhabited α] (p : Problem) (step : Op → List α → α) :
    Array α :=
  p.nodes.foldl (init := Array.mkEmpty p.nodes.size) fun done n =>
    done.push (step n.op (n.args.map fun a => done.getD a default))

/-- Apply `f` if every argument is there. -/
def lift {α : Type u} (f : List α → Option α) (args : List (Option α)) : Option α :=
  (args.mapM id).bind f

/-- The sort of every node, or `none` where it is ill-sorted. -/
def sorts (p : Problem) : Array (Option Srt) := p.fold fun op => lift op.sort

/-- Every node is well-sorted, which includes that it refers only to earlier
nodes, and every assertion is a Boolean term. -/
def wellFormed (p : Problem) : Bool :=
  let sorts := p.sorts
  sorts.all (·.isSome) && p.asserts.all fun a => sorts.getD a none == some .bool

/-- The value of every node in a model, or `none` where it cannot be computed. -/
def values (p : Problem) (m : Model) : Array (Option Val) := p.fold fun op => lift (op.eval m)

/-- Every assertion evaluates to `true` in the model. -/
def holds (p : Problem) (m : Model) : Bool :=
  let values := p.values m
  p.asserts.all fun a => values.getD a none == some (.bool true)

end Problem

end Eremos
