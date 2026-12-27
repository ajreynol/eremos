import Eremos.Script

/-!
# Tests of recognizing the value of a bit-vector
-/

namespace EremosTests.Rewrite

open Eremos

/-- A sum with a term for each pair of a bit and a number, for a bit-vector with `w` bits. -/
def sumOf (w : Nat) (terms : List (Nat × Int)) : Problem := Id.run do
  let mut nodes : Array Node := #[⟨.const "a" (.word w), []⟩, ⟨.word 1 0, []⟩, ⟨.int 0, []⟩]
  let mut last : Option Nat := none
  for (bit, k) in terms do
    let n := nodes.size
    nodes := nodes ++ #[⟨.extract bit bit, [0]⟩, ⟨.eq, [n, 1]⟩, ⟨.int k, []⟩, ⟨.ite, [n + 1, 2, n + 2]⟩]
    if let some sum := last then nodes := nodes.push ⟨.add, [sum, n + 3]⟩
    last := some (nodes.size - 1)
  return { nodes }

/-- Whether the whole sum is the value of the bit-vector. No other node may change. -/
def recognized (w : Nat) (terms : List (Nat × Int)) : Bool :=
  let p := sumOf w terms
  let q := p.recognize
  q.nodes.back? == some ⟨.wordToInt, [0]⟩ && q.nodes.pop == p.nodes.pop

def unchanged (w : Nat) (terms : List (Nat × Int)) : Bool :=
  (sumOf w terms).recognize.nodes == (sumOf w terms).nodes

#guard recognized 2 [(0, 1), (1, 2)]
#guard recognized 4 [(0, 1), (1, 2), (2, 4), (3, 8)]
#guard recognized 128 ((List.range 128).map fun j => (j, 2 ^ j))
-- A bit is missing, at either end or in the middle.
#guard unchanged 4 [(0, 1), (1, 2), (2, 4)]
#guard unchanged 4 [(1, 2), (2, 4), (3, 8)]
#guard unchanged 4 [(0, 1), (2, 4), (3, 8)]
-- A bit counts twice, or for the wrong number.
#guard unchanged 4 [(0, 1), (1, 2), (1, 2), (2, 4), (3, 8)]
#guard unchanged 4 [(0, 1), (1, 2), (2, 5), (3, 8)]
#guard unchanged 4 [(0, 1), (1, 2), (2, 4), (3, -8)]
#guard unchanged 4 [(3, 1), (2, 2), (1, 4), (0, 8)]

/-- The answer in few steps for a script with the number that a word stands for as a sum. -/
def value (assertions : String) : List String :=
  let bit (j : Nat) := s!"(ite (= ((_ extract {j} {j}) a) #b0) 0 {2 ^ j})"
  let sum := (List.range 31).foldl (fun s j => s!"(+ {s} {bit (j + 1)})") (bit 0)
  Script.output (s!"(define-fun value ((a (_ BitVec 32))) Int {sum})
    (declare-const a (_ BitVec 32)) (declare-const b (_ BitVec 32)) (declare-fun f (Int) Int)" ++ assertions ++
    "(check-sat)") { steps := 20000 }

#guard value "(assert (bvult a b)) (assert (<= (f (value b)) (f 0))) (assert (<= (value b) (value a)))" == ["unsat"]
#guard value "(assert (bvult a b)) (assert (< (f (value b)) (f (value a))))" == ["sat"]
#guard value "(assert (forall ((x (_ BitVec 32))) (! (< (f (value x)) (value x)) :pattern ((f (value x))))))
  (assert (= (f (value a)) 5000000000))" == ["unsat"]

end EremosTests.Rewrite
