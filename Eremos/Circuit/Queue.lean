/-!
# A queue of variables

The variables in the order in which conflicts last used them. Moving one to the end takes the same
time for any number of variables, unlike with a heap, and the order changes faster than with scores.
-/

namespace Eremos.Circuit

/-- A list whose elements know their neighbours. Both ends are the index `vars`, for no variable. -/
structure Queue where
  before : Array Nat
  after : Array Nat
  /-- When a variable was last moved. Later variables in the list have greater times. -/
  time : Array Nat
  now : Nat
  /-- All variables after this one have a value. -/
  last : Nat
deriving Inhabited

namespace Queue

/-- The variables that occur, in the order of their numbers. -/
def ofOccurring (occurs : ByteArray) : Queue := Id.run do
  let vars := occurs.size
  let mut before := Array.replicate (vars + 1) vars
  let mut after := Array.replicate (vars + 1) vars
  let mut last := vars
  for v in [0:vars] do
    if occurs.get! v == 1 then
      before := before.set! v last
      after := after.set! last v
      last := v
  return { before := before.set! vars last, after, last, time := Array.range (vars + 1), now := vars }

/-- Whether a variable is in the list. -/
def contains (q : Queue) (v : Nat) : Bool :=
  let ends := q.before.size - 1
  q.before[v]! != ends || q.after[ends]! == v

/-- Make room for more variables. They are not in the list yet. -/
def extend (q : Queue) (more : Nat) : Queue :=
  let { before, after, time, now, last } := q
  let (old, vars) := (before.size - 1, before.size - 1 + more)
  let (first, final) := (after[old]!, before[old]!)
  let rename (v : Nat) : Nat := if v == old then vars else v
  let grow (list : Array Nat) : Array Nat :=
    let list := (list.map rename).set! old vars
    list ++ Array.replicate more vars
  { before := (grow before).set! vars (rename final), after := (grow after).set! vars (rename first)
    time := time ++ Array.replicate more 0, now, last := rename last }

/-- Put a variable without a value at the end that is not in the list. -/
def insert (q : Queue) (v : Nat) : Queue :=
  let { before, after, time, now, .. } := q
  let ends := before.size - 1
  let e := before[ends]!
  { before := (before.set! v e).set! ends v, after := (after.set! e v).set! v ends
    time := time.set! v (now + 1), now := now + 1, last := v }

/-- Move a variable to the end. -/
def bump (q : Queue) (v : Nat) (isFree : Bool) : Queue :=
  let { before, after, time, now, last } := q
  let ends := before.size - 1
  if before[ends]! == v then { before, after, time, now, last }
  else
    let (b, a) := (before[v]!, after[v]!)
    let after := after.set! b a
    let before := before.set! a b
    let e := before[ends]!
    let after := ((after.set! e v).set! v ends)
    let before := (before.set! v e).set! ends v
    -- If `v` was the last one without a value, look before it.
    let last := if isFree then v else if last == v then (if b == ends then e else b) else last
    { before, after, time := time.set! v (now + 1), now := now + 1, last }

/-- A variable has no value any more. -/
@[inline] def free (q : Queue) (v : Nat) : Queue :=
  if q.time[v]! > q.time[q.last]! then { q with last := v } else q

/-- The last variable without a value, from `v` back. -/
partial def find (before : Array Nat) (value : ByteArray) (v : Nat) : Option Nat :=
  if v == before.size - 1 then none
  else if value.get! (2 * v) == 0 then some v
  else find before value before[v]!

end Queue

end Eremos.Circuit
