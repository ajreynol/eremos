import Eremos.Script
import Eremos.Statistics

/-!
# Tests of the trace and the statistics

The clock here goes on by one millisecond with each event, so the output is always the same.
-/

namespace EremosTests.Statistics

open Eremos

def millisecond : Nat := 1000000

/-- Run a script. Returns the trace, without the times, and the statistics. -/
def run (script : String) (limits : Limits := {}) : List String × List String :=
  let tell (e : Event) : StateM (Array String × Statistics × Nat) Unit :=
    modify fun (lines, s, now) =>
      let line := (s.line e now).map fun line => ((line.splitOn " :time ").head?).getD ""
      (lines ++ line.toArray, s.add e now, now + millisecond)
  let ignore (_ : String) : StateM (Array String × Statistics × Nat) Unit := pure ()
  let (_, lines, s, now) := (Script.run script.toUTF8 limits ignore ignore tell).run (#[], { start := 0 }, millisecond)
  (lines.toList, s.lines now)

/-- Whether the statistics have these lines. -/
def has (lines : List String) (statistics : List String) : Bool := statistics.all lines.contains

/-- Whether something with this start is there. -/
def mentions (lines : List String) (start : String) : Bool := lines.any (·.startsWith start)

def instances : List String × List String := run "(declare-fun f (Int) Int) (declare-fun g (Int) Int)
  (assert (forall ((x Int)) (! (= (g (f x)) x) :pattern ((f x)))))
  (assert (= (f 3) (f 4))) (check-sat)"

-- The trace says which engine runs, what its parts do, and what it answers.
#guard instances.1.contains "(engine cover :limit 10000000000)"
#guard mentions instances.1 "(cover search :"
#guard mentions instances.1 "(cover e-matching :instances 2 :terms "
#guard mentions instances.1 "(cover check :accepted true :checked "
#guard instances.1.getLast? == some "(engine cover :answer unsat"
#guard has instances.2 ["cover::instances = { e-matching: 2 }", "cover::instances::total = 2", "cover::runs = 1",
  "cover::answers = 1", "repair::answers = 0", "driver::quantifiers = 1", "driver::checks = 1"]
#guard instances.2.mergeSort == instances.2

/-- The function is not decreasing at any number, so a model has to be found. -/
def model : List String × List String := run "(declare-fun f (Int) Int) (declare-const c Int)
  (assert (forall ((x Int)) (<= (f x) c))) (assert (= (f 1) 5)) (check-sat)"

-- What the search inside another one does counts, but it has no line.
#guard mentions model.1 "(cover model-check :model "
#guard mentions model.1 "(cover certificate :found true"
#guard model.1.length + 1 < model.2.length * 4

-- Numbers are sums over all questions, and the engines take turns.
def turns : List String × List String := run "(declare-const x (_ BitVec 32)) (declare-const y (_ BitVec 32))
  (assert (= (bvmul x y) #x00000023)) (assert (and (bvult #x00000001 x) (bvult y #x00000010))) (check-sat)
  (assert (= x #x00000004)) (check-sat)"
#guard has turns.2 ["driver::checks = 2", "driver::assertions = 5"]
#guard turns.1.contains "(driver round :number 1)"

-- One engine alone, which finds a model by moves.
def moves : List String × List String := run "(declare-const x Int) (declare-const y Int)
  (assert (= (* x y) 391)) (check-sat)" { engine := some "repair" }
#guard mentions moves.1 "(repair search :wrong 0 :moves "
#guard has moves.2 ["repair::answers = 1"]
#guard !mentions moves.2 "cover::"

def circuit : List String × List String := run "(declare-const x (_ BitVec 8))
  (assert (= (bvmul x x) #x03)) (check-sat)" { engine := some "circuit" }
#guard mentions circuit.1 "(circuit build :terms "
#guard mentions circuit.1 "(circuit search :result refuted" || mentions circuit.1 "(circuit search :result limit"
#guard mentions circuit.2 "circuit::gates = "

/-! ## Times -/

#guard Statistics.seconds 1002003999 == "1.002003"
#guard Statistics.milliseconds 1002003999 == "1002.003ms"

/-- Two parts of an engine, then a search inside one, whose time is that of the part that it is in. -/
def timed : Statistics :=
  let all : List (Nat × Event) := [
    (1, { phase := .start, part := "e", counts := [("runs", 1)] }), (3, { part := "a", counts := [("n", 5)] }),
    (4, { part := "a", counts := [("n", 7)], inner := true }), (8, { part := "b", shares := [("m", 2)] }),
    (9, { phase := .finish, part := "e" })]
  all.foldl (init := { start := 0 }) fun s (now, e) => s.add e (now * millisecond)

#guard timed.lines (10 * millisecond) == [
  "driver::time = { other: 1.000ms }", "driver::time::total = 1.000ms", "e::m = { b: 2 }", "e::m::total = 2",
  "e::n = 12", "e::runs = 1", "e::time = { a: 2.000ms, b: 5.000ms, other: 1.000ms }", "e::time::total = 8.000ms",
  "global::totalTime = 10.000ms"]
-- A program that is stopped says what it was doing.
#guard has ((timed.add { phase := .start, part := "f" } (10 * millisecond)).lines (12 * millisecond) (stopped := true))
  ["driver::running = f", "driver::pending = 2.000ms"]
#guard timed.line { part := "a", inner := true } (10 * millisecond) == none

end EremosTests.Statistics
