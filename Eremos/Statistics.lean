import Eremos.Traced
import Std.Data.TreeMap

/-!
# What the program shows about its work

This makes lines of a trace, and statistics, out of the events that the engines tell (`Traced`).
[`docs/output.md`](../docs/output.md) explains them. Nothing here knows an engine or its parts: a new
one appears in the output by itself.

It is pure, so whoever uses it has to say what time it is, in nanoseconds.
-/

namespace Eremos

/-- Numbers by the names of parts. -/
abbrev Shares := Std.TreeMap String Nat

structure Statistics where
  /-- Where the script is, if it has a name. -/
  file : Option String := none
  start : Nat
  /-- When the last event came that was not about an inner search. The time since then is that of the next one. -/
  last : Nat := start
  /-- The engine that is running, and since when. -/
  running : Option (String × Nat) := none
  /-- Numbers for each engine, by its name and theirs. -/
  counts : Shares := {}
  shares : Std.TreeMap String Shares := {}
  /-- How long each part of each engine took. -/
  times : Std.TreeMap String Shares := {}

namespace Statistics

/-- What is not about an engine. -/
def driver : String := "driver"

def owner (s : Statistics) : String := (s.running.map (·.1)).getD driver

private def digits (n width : Nat) : String :=
  let shown := toString n
  "".pushn '0' (width - shown.length) ++ shown

/-- A time in seconds, to the microsecond. -/
def seconds (time : Nat) : String :=
  s!"{time / 1000000000}.{digits (time / 1000 % 1000000) 6}"

/-- A time in milliseconds, to the microsecond. -/
def milliseconds (time : Nat) : String := s!"{time / 1000000}.{digits (time / 1000 % 1000) 3}ms"

/-- The line for an event in the trace, if there is one. `s` has the events before. Numbers that are `0` are
left out. -/
def line (s : Statistics) (e : Event) (now : Nat) : Option String :=
  let show_ (all : List (String × String)) : String := String.join (all.map fun (name, x) => s!" :{name} {x}")
  let numbers := ((e.shares ++ e.counts).filter (·.2 != 0)).map fun (name, n) => (name, toString n)
  if e.inner then none
  else some <| match e.phase with
    | .start => s!"(engine {e.part}{show_ e.words})"
    | .finish =>
      let time := now - (s.running.map (·.2)).getD now
      s!"(engine {e.part}{show_ e.words} :time {seconds time})"
    | .note => s!"({s.owner} {e.part}{show_ e.words})"
    | .did => s!"({s.owner} {e.part}{show_ (e.words ++ numbers)} :time {seconds (now - s.last)})"

/-- Take note of an event. -/
def add (s : Statistics) (e : Event) (now : Nat) : Statistics :=
  let owner := if e.phase == .start then e.part else s.owner
  let plus (n : Nat) (old : Option Nat) : Option Nat := some (old.getD 0 + n)
  let totals := e.shares.map fun (name, n) => (s!"{name}::total", n)
  let counts := (e.counts ++ totals).foldl (init := s.counts) fun counts (name, n) =>
    counts.alter s!"{owner}::{name}" (plus n)
  let shares := e.shares.foldl (init := s.shares) fun shares (name, n) =>
    shares.alter s!"{owner}::{name}" fun old => some ((old.getD {}).alter e.part (plus n))
  let s := { s with counts, shares }
  if e.inner then s
  else
    let part := if e.phase == .did then e.part else "other"
    { s with
      last := now
      times := s.times.alter s!"{s.owner}::time" fun old =>
        some ((old.getD {}).alter part (plus (now - s.last)))
      running := match e.phase with
        | .start => some (e.part, now)
        | .finish => none
        | _ => s.running }

/-- All statistics, in the order of their names. If the program was stopped, they also say where. -/
def lines (s : Statistics) (now : Nat) (stopped : Bool := false) : List String :=
  let showAll (shares : Shares) (f : Nat → String) : String :=
    let all := ", ".intercalate (shares.toList.map fun (part, n) => s!"{part}: {f n}")
    if all.isEmpty then "{}" else "{ " ++ all ++ " }"
  let rest := if !stopped then []
    else [(s!"{driver}::running", s.owner), (s!"{driver}::pending", milliseconds (now - s.last))]
  let all := s.counts.toList.map (fun (name, n) => (name, toString n)) ++
    s.shares.toList.map (fun (name, n) => (name, showAll n toString)) ++
    s.times.toList.map (fun (name, n) => (name, showAll n milliseconds)) ++
    s.times.toList.map (fun (name, n) =>
      (s!"{name}::total", milliseconds (n.foldl (fun sum _ time => sum + time) 0))) ++
    s.file.toList.map (s!"{driver}::filename", ·) ++
    (("global::totalTime", milliseconds (now - s.start)) :: rest)
  (all.mergeSort fun x y => x.1 ≤ y.1).map fun (name, x) => s!"{name} = {x}"

end Statistics

end Eremos
