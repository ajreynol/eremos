import Eremos.Model
import Eremos.TextOp
import Eremos.Word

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
opaque, so that adding one does not mean changing every engine. Sorts are in
`Eremos/Sort.lean`, and values in `Eremos/Model.lean`.
-/

namespace Eremos

inductive Op where
  /-- A declared constant. -/
  | const (name : String) (srt : Srt)
  /-- A declared function with at least one parameter, applied to arguments of the sorts
  `params`. -/
  | apply (name : String) (params : List Srt) (result : Srt)
  /-- A bound variable. The level is the number of variables bound further out, so a term
  can be put for a variable without capturing anything. -/
  | var (level : Nat) (srt : Srt)
  /-- The argument holds for every value of the variable. -/
  | forall (level : Nat) (srt : Srt)
  /-- A value of the variable for which the argument is false, if there is one. -/
  | witness (level : Nat) (srt : Srt)
  | bool (b : Bool)
  | int (n : Int)
  | not
  | and
  | or
  /-- Equality of two terms of the same sort, whatever it is. -/
  | eq
  /-- No two of the arguments are equal. They all have one sort, whatever it is. -/
  | distinct
  | ite
  | add
  | mul
  | le
  /-- Division by a literal other than `0`, rounded as in SMT-LIB. -/
  | div (k : Int)
  /-- The remainder of `div`, which is never negative. -/
  | mod (k : Int)
  /-- Division by any term. By `0`, it is a function of the first argument that the model
  gives. -/
  | quotient
  /-- The remainder of `quotient`. That of `0` is also up to the model. -/
  | remainder
  /-- A literal for a real number. The operators on real numbers are not those on integers, so
  that a rule for one kind says nothing about the other. -/
  | real (q : Rat)
  | realAdd
  | realMul
  | realLe
  /-- Division of real numbers. By `0`, it is a function of the first argument that the model
  gives. -/
  | realDiv
  | toReal
  /-- The greatest integer that is not greater. -/
  | floor
  /-- A bit-vector literal, with `n < 2 ^ width`. -/
  | word (width n : Nat)
  | wordUnary (f : WordUnary) (width : Nat)
  | wordBinary (f : WordBinary) (width : Nat)
  /-- Unsigned comparison: the first is less than the second. -/
  | wordLt
  /-- The bits of the first, above those of the second, which has width `low`. -/
  | concat (low : Nat)
  /-- The bits from `low` to `high`. -/
  | extract (high low : Nat)
  /-- Add `count` zeros above. -/
  | zeroExtend (count : Nat)
  /-- Add `count` copies of the highest of `width` bits above it. -/
  | signExtend (width count : Nat)
  /-- The number that a bit-vector stands for, without a sign. -/
  | wordToInt
  | intToWord (width : Nat)
  /-- The constructor with index `c` of a datatype, applied to all of its fields. -/
  | construct (d : Datatype) (c : Nat)
  /-- The field with index `field` of a value that the constructor with index `c` builds. Of
  another value, it is whatever the model gives it. -/
  | select (d : Datatype) (c field : Nat)
  /-- Whether the constructor with index `c` builds a value. -/
  | test (d : Datatype) (c : Nat)
  /-- The element of an array at an index. -/
  | read
  /-- The array with another element at an index: `write a i e`. -/
  | write
  /-- An index at which two arrays have different elements, if there is one. No script has this
  operator. The search uses it, also for sets. -/
  | difference
  /-- The set without elements. -/
  | emptySet (element : Srt)
  /-- The set with one element. -/
  | singleton
  | setOp (f : SetOp)
  /-- Whether a set has an element. The set comes first, as for `read`. -/
  | member
  /-- Whether a set has exactly one element. -/
  | isSingleton (element : Srt)
  /-- An operator on strings, or one with a string as its result. -/
  | text (f : TextOp)
deriving DecidableEq, Repr, Hashable, Inhabited

def Op.sort : Op → List Srt → Option Srt
  | .const _ s, [] => some s
  | .apply _ params s, args => if params ≠ [] ∧ args = params then some s else none
  | .var _ s, [] => some s
  | .forall _ _, [.bool] => some .bool
  | .witness _ s, [.bool] => some s
  | .bool _, [] => some .bool
  | .int _, [] => some .int
  | .not, [.bool] => some .bool
  | .and, [.bool, .bool] => some .bool
  | .or, [.bool, .bool] => some .bool
  | .eq, [s, t] => if s = t then some .bool else none
  | .distinct, s :: ss => if ∀ t ∈ ss, t = s then some .bool else none
  | .ite, [.bool, s, t] => if s = t then some s else none
  | .add, [.int, .int] => some .int
  | .mul, [.int, .int] => some .int
  | .le, [.int, .int] => some .bool
  | .div k, [.int] => if k = 0 then none else some .int
  | .mod k, [.int] => if k = 0 then none else some .int
  | .quotient, [.int, .int] => some .int
  | .remainder, [.int, .int] => some .int
  | .real _, [] => some .real
  | .realAdd, [.real, .real] => some .real
  | .realMul, [.real, .real] => some .real
  | .realLe, [.real, .real] => some .bool
  | .realDiv, [.real, .real] => some .real
  | .toReal, [.int] => some .real
  | .floor, [.real] => some .int
  | .word w n, [] => if n < 2 ^ w then some (.word w) else none
  | .wordUnary _ w, [.word v] => if v = w then some (.word w) else none
  | .wordBinary _ w, [.word u, .word v] => if u = w ∧ v = w then some (.word w) else none
  | .wordLt, [.word u, .word v] => if u = v then some .bool else none
  | .concat w, [.word u, .word v] => if v = w then some (.word (u + v)) else none
  | .extract h l, [.word w] => if l ≤ h ∧ h < w then some (.word (h + 1 - l)) else none
  | .zeroExtend k, [.word w] => some (.word (k + w))
  | .signExtend w k, [.word v] => if v = w then some (.word (k + w)) else none
  | .wordToInt, [.word _] => some .int
  | .intToWord w, [.int] => some (.word w)
  | .construct d c, args => if d.fields c = some args then some (.datatype d) else none
  | .select d c k, [.datatype e] => if e = d then (d.fields c).bind (·[k]?) else none
  | .test d c, [.datatype e] => if e = d ∧ (d.fields c).isSome then some .bool else none
  | .read, [.array s t, u] => if u = s then some t else none
  | .write, [.array s t, u, v] => if u = s ∧ v = t then some (.array s t) else none
  | .difference, [.array s t, u] => if u = .array s t then some s else none
  | .difference, [.set s, u] => if u = .set s then some s else none
  | .emptySet s, [] => some (.set s)
  | .singleton, [s] => some (.set s)
  | .setOp _, [.set s, u] => if u = .set s then some (.set s) else none
  | .member, [.set s, u] => if u = s then some .bool else none
  | .isSingleton s, [.set t] => if t = s then some .bool else none
  | .text f, ss => if ss = f.params ∧ f.valid then some f.result else none
  | _, _ => none

/-- The variable that an operator binds in its argument, if any. -/
def Op.binds : Op → Option (Nat × Srt)
  | .forall l s | .witness l s => some (l, s)
  | _ => none

/-- The value of an application, given the constants and the arguments. `none` means
that this evaluator cannot tell, not that there is no value. -/
def Op.eval (m : Model) : Op → List Val → Option Val
  | .const x s, [] => m.get x s
  | .apply f ps s, vs => if vs.length = ps.length then m.apply ⟨f, ps, s⟩ vs else none
  | .bool b, [] => some (.bool b)
  | .int n, [] => some (.int n)
  | .not, [.bool x] => some (.bool !x)
  | .and, [.bool x, .bool y] => some (.bool (x && y))
  | .or, [.bool x, .bool y] => some (.bool (x || y))
  | .eq, [u, v] => some (.bool (decide (u = v)))
  | .distinct, vs => some (.bool (decide (vs.Pairwise (· ≠ ·))))
  | .ite, [.bool c, u, v] => some (if c then u else v)
  | .add, [.int x, .int y] => some (.int (x + y))
  | .mul, [.int x, .int y] => some (.int (x * y))
  | .le, [.int x, .int y] => some (.bool (decide (x ≤ y)))
  | .div k, [.int x] => if k = 0 then none else some (.int (x / k))
  | .mod k, [.int x] => if k = 0 then none else some (.int (x % k))
  | .quotient, [.int x, .int y] =>
    if y = 0 then m.apply .quotient [.int x] else some (.int (x / y))
  | .remainder, [.int x, .int y] =>
    if y = 0 then m.apply .remainder [.int x] else some (.int (x % y))
  | .real q, [] => some (.real q)
  | .realAdd, [.real x, .real y] => some (.real (x + y))
  | .realMul, [.real x, .real y] => some (.real (x * y))
  | .realLe, [.real x, .real y] => some (.bool (decide (x ≤ y)))
  | .realDiv, [.real x, .real y] =>
    if y = 0 then m.apply .ratio [.real x] else some (.real (x / y))
  | .toReal, [.int x] => some (.real x)
  | .floor, [.real x] => some (.int x.floor)
  | .word w n, [] => if n < 2 ^ w then some (.word w (.ofNat w n)) else none
  | .wordUnary f w, [.word u x] =>
    if u = w then some (.word w (.ofNat w (f.apply w x.toNat))) else none
  | .wordBinary f w, [.word u x, .word v y] =>
    if u = w ∧ v = w then some (.word w (.ofNat w (f.apply w x.toNat y.toNat))) else none
  | .wordLt, [.word _ x, .word _ y] => some (.bool (decide (x.toNat < y.toNat)))
  | .concat w, [.word u x, .word v y] =>
    if v = w then some (.word (u + w) (.ofNat (u + w) (x.toNat * 2 ^ w + y.toNat))) else none
  | .extract h l, [.word _ x] =>
    if l ≤ h then some (.word (h + 1 - l) (.ofNat (h + 1 - l) (x.toNat / 2 ^ l))) else none
  | .zeroExtend k, [.word w x] => some (.word (k + w) (.ofNat (k + w) x.toNat))
  | .signExtend w k, [.word v x] =>
    if v = w then some (.word (k + w) (.ofNat (k + w) (Eremos.signExtend w k x.toNat))) else none
  | .wordToInt, [.word _ x] => some (.int x.toNat)
  | .intToWord w, [.int n] => some (.word w (.ofInt w n))
  | .construct d c, vs => some (.built d c vs)
  | .select d c k, [.built e c' vs] =>
    match d.fields c with
    | some ss =>
      if e ≠ d then none
      else if c' = c then if vs.length = ss.length then vs[k]? else none
      else ss[k]?.bind fun s => m.apply (.select d c k s) [.built e c' vs]
    | none => none
  | .test d c, [.built e c' _] => if e = d then some (.bool (c' == c)) else none
  | .read, [a, i] => a.read i
  | .write, [a, i, e] => a.write i e
  | .emptySet s, [] => some (.set (.nothing s))
  | .singleton, [v] =>
    if v.proper m.sizes then some (.set (.updated v (.bool true) (.nothing v.srt))) else none
  | .setOp f, [.set a, .set b] => match a.srt with
    | .array s _ => if a.proper m.sizes then (f.eval s a b).map .set else none
    | _ => none
  | .member, [.set a, i] => a.read i
  | .isSingleton s, [.set a] =>
    if a.proper m.sizes ∧ a.srt = .array s .bool ∧ a.base = some (.bool false) then
      some (.bool (a.entries.length == 1))
    else none
  | .text f, vs => f.eval vs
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
  /-- Hints, which mean nothing: a quantifier, and terms with its variables. Where ground
  terms match all of these, an instance may be useful. -/
  patterns : Array (Nat × List Nat) := #[]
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

/-- Every assertion evaluates to `true` in the model, and its values have the right sorts. -/
def holds (p : Problem) (m : Model) : Bool :=
  let values := p.values m
  m.proper && p.asserts.all fun a => values.getD a none == some (.bool true)

end Problem

/-- All pairs of elements at different places of a list. -/
def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | a :: as => as.map (a, ·) ++ pairsOf as

end Eremos
