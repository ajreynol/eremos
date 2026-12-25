import Std.Tactic.BVDecide.LRAT.Actions

/-!
# What the search has learned

A log of the clauses that a search adds, each with the numbers of the clauses that imply it. If one
of them is empty, the log is a refutation, and `Log.refutation` takes the part that matters out of
it. Nothing here is proven, because a checker repeats that part.

The log can have millions of numbers, so it holds them as bytes.
-/

namespace Eremos.Circuit

structure Log where
  /-- How many clauses there were at the start. They have the numbers from `1` on. -/
  given : Nat := 0
  /-- For each step, the literals and the hints, each after how many they are. A step without hints
  is a clause that was given later. -/
  bytes : ByteArray := .empty
  /-- Where each step starts. -/
  starts : Array Nat := #[]
deriving Inhabited

namespace Log

/-- Write a number, seven bits in a byte. The highest bit says that there are more. -/
partial def write (bytes : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then bytes.push n.toUInt8 else write (bytes.push (n % 128 + 128).toUInt8) (n / 128)

/-- Read a number, and where the next one starts. -/
partial def read (bytes : ByteArray) (i : Nat) (shift : Nat := 1) (n : Nat := 0) : Nat × Nat :=
  let b := (bytes.get! i).toNat
  if b < 128 then (n + b * shift, i + 1) else read bytes (i + 1) (shift * 128) (n + (b - 128) * shift)

/-- Write down a clause and the clauses that imply it: if all literals of the clause are false, each
of them makes one more literal true, up to the last one, which is false. Also gives its number. -/
def add (log : Log) (literals hints : Array Nat) : Log × Nat :=
  let { given, bytes, starts } := log
  let starts := starts.push bytes.size
  let id := given + starts.size
  let bytes := literals.foldl write (write bytes literals.size)
  -- Differences of numbers are shorter.
  let bytes := hints.foldl (fun bytes h => write bytes (id - h)) (write bytes hints.size)
  ({ given, starts, bytes }, id)

private def readMany (bytes : ByteArray) (i : Nat) : Array Nat × Nat := Id.run do
  let (n, i) := read bytes i
  let mut i := i
  let mut all := Array.mkEmpty n
  for _ in [0:n] do
    let (x, j) := read bytes i
    all := all.push x
    i := j
  return (all, i)

/-- The steps that lead to the last one, which is the empty clause, and the given clauses that they
need. In the steps, only these have numbers. `clauses` are those of the start. -/
def refutation (log : Log) (clauses : Array (Array Nat)) :
    Array (Array Nat) × Array Std.Tactic.BVDecide.LRAT.IntAction := Id.run do
  let n := log.starts.size
  if n == 0 then return (#[], #[])
  -- Which steps the last one needs.
  let mut needed := ByteArray.mk (Array.replicate n 0)
  needed := needed.set! (n - 1) 1
  let mut used := ByteArray.mk (Array.replicate log.given 0)
  let mut later := #[]
  let mut steps : Array (Array Nat × Array Nat) := #[]
  for back in [0:n] do
    let k := n - 1 - back
    if needed.get! k == 1 then
      let (literals, i) := readMany log.bytes log.starts[k]!
      let id := log.given + k + 1
      let hints := (readMany log.bytes i).1.map (id - ·)
      if hints.isEmpty then
        later := later.push (id, literals)
        needed := needed.set! k 0
      else
        for h in hints do
          if h > log.given then needed := needed.set! (h - log.given - 1) 1
          else used := used.set! (h - 1) 1
        steps := steps.push (literals, hints)
  -- They get new numbers without gaps.
  let mut number := Array.replicate (log.given + n + 1) 0
  let mut given := #[]
  for k in [0:log.given] do
    if used.get! k == 1 then
      given := given.push clauses[k]!
      number := number.set! (k + 1) given.size
  for (old, literals) in later do
    given := given.push literals
    number := number.set! old given.size
  let mut id := given.size
  for k in [0:n] do
    if needed.get! k == 1 then
      id := id + 1
      number := number.set! (log.given + k + 1) id
  let mut actions := Array.mkEmpty steps.size
  id := given.size
  for back in [0:steps.size] do
    let (literals, hints) := steps[steps.size - 1 - back]!
    id := id + 1
    let hints := hints.map (number[·]!)
    actions := actions.push <|
      if literals.isEmpty then .addEmpty id hints
      else .addRup id (literals.map fun l =>
        if l % 2 == 0 then Int.ofNat (l / 2 + 1) else -Int.ofNat (l / 2 + 1)) hints
  return (given, actions)

end Log

end Eremos.Circuit
