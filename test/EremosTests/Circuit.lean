import Eremos.Script
import Eremos.Solve

/-!
# Tests of the engine for circuits

The proofs say that its refutations are right. These tests are about what they leave open: that it
finds models and refutations, and that the checker accepts them.
-/

namespace EremosTests.Circuit

open Eremos Eremos.Circuit

def answer (nodes : List Node) (asserts : List Nat) (steps : Nat := 1000000) : Result :=
  solve { nodes := nodes.toArray, asserts := asserts.toArray } { steps, engine := some "circuit" }

def isSat (nodes : List Node) (asserts : List Nat) : Bool := answer nodes asserts matches .sat _
def isUnsat (nodes : List Node) (asserts : List Nat) : Bool := answer nodes asserts matches .unsat

def p : Node := ⟨.const "p" .bool, []⟩
def q : Node := ⟨.const "q" .bool, []⟩
def x (w : Nat) : Node := ⟨.const "x" (.word w), []⟩
def y (w : Nat) : Node := ⟨.const "y" (.word w), []⟩
def word (w n : Nat) : Node := ⟨.word w n, []⟩
def binary (f : WordBinary) (w a b : Nat) : Node := ⟨.wordBinary f w, [a, b]⟩

/-! ## Every operator, with the value that it has and another one -/

/-- Whether `x = m` and `y = n` make the operator equal to `r` and to nothing else. -/
def computes (op : Op) (args : List Nat) (w v m n r : Nat) : Bool :=
  let nodes := [x w, y w, word w m, word w n, ⟨.eq, [0, 2]⟩, ⟨.eq, [1, 3]⟩, ⟨op, args⟩, word v r,
    ⟨.eq, [6, 7]⟩, ⟨.not, [8]⟩]
  isSat nodes [4, 5, 8] && isUnsat nodes [4, 5, 9]

#guard computes (.wordBinary .and 8) [0, 1] 8 8 0b11001010 0b10011100 0b10001000
#guard computes (.wordBinary .or 8) [0, 1] 8 8 0b11001010 0b10011100 0b11011110
#guard computes (.wordBinary .xor 8) [0, 1] 8 8 0b11001010 0b10011100 0b01010110
#guard computes (.wordBinary .add 8) [0, 1] 8 8 200 100 44
#guard computes (.wordBinary .mul 8) [0, 1] 8 8 20 13 4
#guard computes (.wordBinary .udiv 8) [0, 1] 8 8 200 7 28
#guard computes (.wordBinary .udiv 8) [0, 1] 8 8 200 0 255
#guard computes (.wordBinary .urem 8) [0, 1] 8 8 200 7 4
#guard computes (.wordBinary .urem 8) [0, 1] 8 8 200 0 200
#guard computes (.wordBinary .shl 8) [0, 1] 8 8 200 3 64
#guard computes (.wordBinary .shl 8) [0, 1] 8 8 200 8 0
#guard computes (.wordBinary .lshr 8) [0, 1] 8 8 200 3 25
#guard computes (.wordBinary .lshr 8) [0, 1] 8 8 200 255 0
#guard computes (.wordUnary .not 8) [0] 8 8 200 0 55
#guard computes (.wordUnary .neg 8) [0] 8 8 200 0 56
#guard computes (.concat 8) [0, 1] 8 16 2 1 513
#guard computes (.extract 6 3) [0] 8 4 200 0 9
#guard computes (.zeroExtend 4) [0] 8 12 200 0 200
#guard computes (.signExtend 8 4) [0] 8 12 200 0 4040
#guard computes (.signExtend 8 4) [0] 8 12 100 0 100
#guard isUnsat [x 8, word 8 200, ⟨.wordLt, [0, 1]⟩, word 8 199, ⟨.wordLt, [3, 0]⟩] [2, 4]
#guard isSat [x 8, word 8 200, ⟨.wordLt, [0, 1]⟩, word 8 198, ⟨.wordLt, [3, 0]⟩] [2, 4]
#guard isUnsat [p, x 8, y 8, ⟨.ite, [0, 1, 2]⟩, ⟨.eq, [3, 1]⟩, ⟨.not, [4]⟩] [0, 5]
#guard isUnsat [p, q, ⟨.ite, [0, 1, 0]⟩, ⟨.and, [0, 1]⟩, ⟨.eq, [2, 3]⟩, ⟨.not, [4]⟩] [5]

-- A shift by a constant only moves wires, and does the same as one that moves them step by step.
#guard isUnsat [x 8, word 8 3, binary .shl 8 0 1, y 8, binary .shl 8 0 3, ⟨.eq, [3, 1]⟩,
  ⟨.eq, [2, 4]⟩, ⟨.not, [6]⟩] [5, 7]
#guard isUnsat [x 8, word 8 9, binary .lshr 8 0 1, word 8 0, ⟨.eq, [2, 3]⟩, ⟨.not, [4]⟩] [5]

/-! ## Problems that need a search -/

-- x + y = y + x, and x * y = y * x.
#guard isUnsat [x 8, y 8, binary .add 8 0 1, binary .add 8 1 0, ⟨.eq, [2, 3]⟩, ⟨.not, [4]⟩] [5]
#guard isUnsat [x 4, y 4, binary .mul 4 0 1, binary .mul 4 1 0, ⟨.eq, [2, 3]⟩, ⟨.not, [4]⟩] [5]
-- 143 = 11 * 13, and 139 has no factors whose product does not overflow.
def product (n : Nat) : List Node :=
  [x 8, y 8, binary .mul 8 0 1, word 8 n, ⟨.eq, [2, 3]⟩, word 8 1, ⟨.wordLt, [5, 0]⟩,
    ⟨.wordLt, [5, 1]⟩, word 8 16, ⟨.wordLt, [0, 8]⟩, ⟨.wordLt, [1, 8]⟩]
#guard isSat (product 143) [4, 6, 7, 9, 10]
#guard isUnsat (product 139) [4, 6, 7, 9, 10]

/-! ## Products and sums with few gates -/

/-- How many gates the circuit for these nodes has. -/
def gates (nodes : List Node) (asserts : List Nat) : Nat :=
  let p : Problem := { nodes := nodes.toArray, asserts := asserts.toArray }
  let planner := plan (Context.of p) false
  let q := p.extend (planner.context.problem.nodes.extract p.nodes.size)
  (build (Context.of q) planner.steps).gates.decls.size

/-- Whether the product of words with `u` bits, of which the first is `m` and the second is `n`, is right after
they are extended to `w` bits, with zeros or with their signs. -/
def multiplies (u w m n : Nat) : Bool := [true, false].all fun signed =>
  let extend (a : Nat) : Node := ⟨if signed then .signExtend u (w - u) else .zeroExtend (w - u), [a]⟩
  let value (n : Nat) : Int := if signed then (BitVec.ofNat u n).toInt else n
  let nodes := [x u, y u, word u m, word u n, ⟨.eq, [0, 2]⟩, ⟨.eq, [1, 3]⟩, extend 0, extend 1,
    binary .mul w 6 7, word w (BitVec.ofInt w (value m * value n)).toNat, ⟨.eq, [8, 9]⟩, ⟨.not, [10]⟩]
  isSat nodes [4, 5, 10] && isUnsat nodes [4, 5, 11]
#guard (List.range 8).all fun m => (List.range 8).all fun n => multiplies 3 8 m n && multiplies 3 5 m n

-- The product of two bytes with signs has 16 bits, and 32 bits do not need more gates.
def byteProduct (w : Nat) : List Node :=
  [x 8, y 8, ⟨.signExtend 8 (w - 8), [0]⟩, ⟨.signExtend 8 (w - 8), [1]⟩, binary .mul w 2 3, word w 77,
    ⟨.eq, [4, 5]⟩]
#guard gates (byteProduct 32) [6] < 1000
#guard isSat (byteProduct 32) [6]

#guard digits 65599 == [(0, false), (6, true), (16, true)]
#guard (List.range 600).all fun n =>
  let k : Int := n - 300
  let found := digits k
  found.foldl (init := (0 : Int)) (fun sum (shift, sign) => if sign then sum + 2 ^ shift else sum - 2 ^ shift) == k &&
    (found.zip found.tail).all fun (a, b) => a.1 + 1 < b.1

/-- `x * 65599 - 3 * (y - x) = 5`, which needs three rows for `x` and two for `y`. -/
def multiples : List Node :=
  [x 32, y 32, word 32 65599, binary .mul 32 0 2, ⟨.wordUnary .neg 32, [0]⟩, binary .add 32 1 4, word 32 3,
    binary .mul 32 5 6, ⟨.wordUnary .neg 32, [7]⟩, binary .add 32 3 8, word 32 5, ⟨.eq, [9, 10]⟩]
#guard gates multiples [11] < 1600
#guard isSat multiples [11]
-- The same sum in two ways, `x * 7 + y` and `y - x + 8 * x`, and the same equation with its sides exchanged.
#guard isUnsat [x 32, y 32, word 32 7, binary .mul 32 0 2, binary .add 32 3 1, ⟨.wordUnary .neg 32, [0]⟩,
  binary .add 32 1 5, word 32 8, binary .mul 32 0 7, binary .add 32 6 8, ⟨.eq, [4, 9]⟩, ⟨.not, [10]⟩] [11]
#guard isUnsat [x 32, y 32, ⟨.wordUnary .neg 32, [1]⟩, binary .add 32 0 2, word 32 9, ⟨.eq, [3, 4]⟩,
  binary .add 32 1 4, ⟨.eq, [0, 6]⟩, ⟨.not, [7]⟩] [5, 8]
#guard isUnsat [x 32, word 32 4294967295, binary .mul 32 0 1, ⟨.wordUnary .neg 32, [0]⟩, ⟨.eq, [2, 3]⟩,
  ⟨.not, [4]⟩] [5]

/-- Whether two words over `x` and `y`, the nodes 0 and 1, are equal. The nodes 2 and 3 are the literals 1
and 2, and `nodes` starts at 4. -/
def sameWords (nodes : List Node) (a b : Nat) : Bool :=
  let nodes := [x 32, y 32, word 32 1, word 32 2] ++ nodes
  isUnsat (nodes ++ [⟨.eq, [a, b]⟩, ⟨.not, [nodes.length]⟩]) [nodes.length + 1]
def timesWord (a b : Nat) : Node := binary .mul 32 a b
def plusWord (a b : Nat) : Node := binary .add 32 a b
def shifted (a b : Nat) : Node := binary .shl 32 a b
-- x * (y * y) = y * (y * x)
#guard sameWords [timesWord 1 1, timesWord 0 4, timesWord 1 0, timesWord 1 6] 5 7
-- The same with long sums as factors, for which it must not be multiplied out: `s * (t * t) = t * (t * s)`.
def longSum (start last : Nat) : List Node :=
  (List.range 12).map (fun k => ⟨.const s!"z{start + k}" (.word 32), []⟩) ++
    plusWord start (start + 1) :: (List.range 10).map fun k => plusWord (last + k) (start + 2 + k)
#guard sameWords (longSum 4 16 ++ longSum 27 39 ++
  [timesWord 49 49, timesWord 26 50, timesWord 49 26, timesWord 49 52]) 51 53
-- (x + y) * (x + y) = x * x + (2 * x * y + y * y), but without the factor there is a counterexample.
#guard sameWords [plusWord 0 1, timesWord 4 4, timesWord 0 0, timesWord 0 1, timesWord 7 3, timesWord 1 1,
  plusWord 8 9, plusWord 6 10] 5 11
#guard isSat [x 8, y 8, binary .add 8 0 1, binary .mul 8 2 2, binary .mul 8 0 0, binary .mul 8 1 1,
  binary .add 8 4 5, ⟨.eq, [3, 6]⟩, ⟨.not, [7]⟩] [8]
-- A shift is a product with a power: (x * y) << y = x * (y << y), and also if the first one says 1 << y.
#guard sameWords [timesWord 0 1, shifted 4 1, shifted 1 1, timesWord 0 6] 5 7
#guard sameWords [shifted 2 1, timesWord 4 0, shifted 0 1] 5 6
-- x + 0 and -(-x) are x, so no gates are needed.
#guard gates [x 32, word 32 0, plusWord 0 1, ⟨.wordUnary .neg 32, [2]⟩, ⟨.wordUnary .neg 32, [3]⟩,
  ⟨.eq, [4, 0]⟩] [5] < 5

/-! ## Constants that equations replace -/

-- x = y + 1 and y = x + 1 replace each other, so one must stay a variable.
#guard isUnsat [x 8, y 8, word 8 1, binary .add 8 1 2, binary .add 8 0 2, ⟨.eq, [0, 3]⟩,
  ⟨.eq, [1, 4]⟩] [5, 6]
-- p = (p ∧ q) and q = ¬p, through nodes that wait for each other.
#guard isSat [p, q, ⟨.and, [0, 1]⟩, ⟨.eq, [0, 2]⟩, ⟨.not, [0]⟩, ⟨.eq, [1, 4]⟩] [3, 5]
#guard isUnsat [p, q, ⟨.and, [0, 1]⟩, ⟨.eq, [0, 2]⟩, ⟨.not, [0]⟩, ⟨.eq, [1, 4]⟩, ⟨.not, [1]⟩]
  [3, 5, 6]
-- An `or` that is known to be true, and used in another term before that is said.
#guard isUnsat [p, q, ⟨.or, [0, 1]⟩, ⟨.eq, [2, 0]⟩, ⟨.not, [0]⟩, ⟨.not, [1]⟩] [2, 4, 5]
#guard isSat [p, q, ⟨.or, [0, 1]⟩, ⟨.eq, [2, 0]⟩, ⟨.not, [1]⟩] [2, 3, 4]

-- A term that is both true and false, as itself and below other nodes.
#guard isUnsat [p, ⟨.not, [0]⟩] [0, 1]
#guard isUnsat [x 8, y 8, ⟨.eq, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [3]⟩] [3, 4]
#guard isUnsat [p, q, ⟨.and, [0, 1]⟩, ⟨.not, [1]⟩] [2, 3]

/-! ## Arrays -/

def bytes : Srt := .array (.word 8) (.word 8)
def a : Node := ⟨.const "a" bytes, []⟩
def b : Node := ⟨.const "b" bytes, []⟩
def read (a i : Nat) : Node := ⟨.read, [a, i]⟩
def write (a i e : Nat) : Node := ⟨.write, [a, i, e]⟩

-- Reading what was written, at the same index, at another one, and at one that may be the same.
#guard isUnsat [a, x 8, y 8, write 0 1 2, read 3 1, ⟨.eq, [4, 2]⟩, ⟨.not, [5]⟩] [6]
#guard isUnsat [a, x 8, y 8, write 0 1 2, word 8 1, binary .add 8 1 4, read 3 5, read 0 5,
  ⟨.eq, [6, 7]⟩, ⟨.not, [8]⟩] [9]
def maybeSame : List Node :=
  [a, x 8, y 8, word 8 7, write 0 1 3, read 4 2, read 0 2, ⟨.eq, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.eq, [1, 2]⟩,
    ⟨.not, [9]⟩]
#guard isSat maybeSame [8]
#guard isUnsat maybeSame [8, 10]
-- Equal indices have equal elements, which is a fact that the search needs.
def twoReads : List Node :=
  [a, x 8, y 8, read 0 1, read 0 2, ⟨.eq, [3, 4]⟩, ⟨.not, [5]⟩, ⟨.wordLt, [1, 2]⟩, ⟨.wordLt, [2, 1]⟩,
    ⟨.not, [7]⟩, ⟨.not, [8]⟩]
#guard isSat twoReads [6]
#guard isUnsat twoReads [6, 9, 10]
-- Equal arrays have equal elements, and different ones have a difference.
def twoArrays : List Node :=
  [a, b, x 8, y 8, write 0 2 3, write 1 2 3, ⟨.eq, [4, 5]⟩, read 0 2, read 1 2, ⟨.eq, [7, 8]⟩,
    ⟨.eq, [0, 1]⟩, ⟨.not, [10]⟩, ⟨.not, [9]⟩]
#guard isSat twoArrays [6, 11]
#guard isSat twoArrays [6, 9]
#guard isUnsat twoArrays [6, 9, 11]
#guard isUnsat twoArrays [10, 12]
-- An array that depends on a condition.
def chosen : List Node :=
  [a, b, p, ⟨.ite, [2, 0, 1]⟩, x 8, read 3 4, read 0 4, read 1 4, ⟨.eq, [5, 6]⟩, ⟨.eq, [5, 7]⟩,
    ⟨.not, [8]⟩, ⟨.not, [9]⟩]
#guard isSat chosen [10]
#guard isUnsat chosen [2, 10]
#guard isUnsat chosen [10, 11]
-- An array that is equal to a term about another one, or about itself.
def updated : List Node :=
  [a, b, x 8, y 8, write 1 2 3, ⟨.eq, [0, 4]⟩, read 0 2, ⟨.eq, [6, 3]⟩, ⟨.not, [7]⟩, write 0 2 3,
    ⟨.eq, [0, 9]⟩]
#guard isSat updated [5, 7]
#guard isUnsat updated [5, 8]
#guard isUnsat updated [10, 8]
-- An index with two values: three elements that all differ need more of them.
#guard isUnsat [⟨.const "a" (.array .bool (.word 2)), []⟩, p, q, read 0 1, read 0 2, ⟨.eq, [3, 4]⟩,
  ⟨.not, [5]⟩, ⟨.eq, [1, 2]⟩] [6, 7]

/-! ## Functions -/

def f (args : List Nat) : Node := ⟨.apply "f" [.word 8, .word 8] (.word 8), args⟩
def calls : List Node :=
  [x 8, y 8, f [0, 1], f [1, 0], ⟨.eq, [2, 3]⟩, ⟨.not, [4]⟩, ⟨.eq, [0, 1]⟩, f [2, 0], f [3, 0],
    ⟨.eq, [7, 8]⟩, ⟨.not, [9]⟩]
#guard isSat calls [5]
#guard isUnsat calls [5, 6]
#guard isSat calls [10]
#guard isUnsat calls [4, 10]
-- A predicate, and a function whose values are arrays.
def g (i : Nat) : Node := ⟨.apply "g" [.word 8] .bool, [i]⟩
#guard isUnsat [x 8, y 8, g 0, g 1, ⟨.not, [3]⟩, ⟨.eq, [0, 1]⟩] [2, 4, 5]
#guard isSat [x 8, y 8, g 0, g 1, ⟨.not, [3]⟩] [2, 4]
def h (i : Nat) : Node := ⟨.apply "h" [.word 8] bytes, [i]⟩
#guard isUnsat [x 8, y 8, h 0, h 1, read 2 0, read 3 0, ⟨.eq, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.eq, [0, 1]⟩]
  [7, 8]
#guard isSat [x 8, y 8, h 0, h 1, read 2 0, read 3 0, ⟨.eq, [4, 5]⟩, ⟨.not, [6]⟩] [7]
-- Arguments of a declared sort, which nothing compares.
def u (name : String) : Node := ⟨.const name (.declared 0), []⟩
def k (i : Nat) : Node := ⟨.apply "k" [.declared 0] (.word 8), [i]⟩
#guard isSat [u "c", u "d", k 0, k 1, ⟨.eq, [2, 3]⟩, ⟨.not, [4]⟩] [5]

/-! ## Terms of declared sorts -/

def eq (a b : Nat) : Node := ⟨.eq, [a, b]⟩
def no (a : Nat) : Node := ⟨.not, [a]⟩
def or (a b : Nat) : Node := ⟨.or, [a, b]⟩
def and (a b : Nat) : Node := ⟨.and, [a, b]⟩
def next (i : Nat) : Node := ⟨.apply "next" [.declared 0] (.declared 0), [i]⟩
def times (i j : Nat) : Node := ⟨.apply "times" [.declared 0, .declared 0] (.declared 0), [i, j]⟩

-- Equations that follow from others, also in the other order.
def three : List Node :=
  [u "c", u "d", u "e", eq 0 1, eq 2 1, eq 0 2, no 5, eq 1 0, no 7, ⟨.distinct, [0, 1, 2]⟩,
    ⟨.distinct, [0, 1, 0]⟩, no 9]
#guard isUnsat three [3, 4, 6]
#guard isSat three [3, 6]
#guard isUnsat three [3, 8]
#guard isSat three [9]
#guard isUnsat three [9, 4]
#guard isUnsat three [10]
-- Functions of equal terms are equal, also in terms that nothing compares.
def fives : List Node :=
  [u "c", next 0, next 1, next 2, next 3, next 4, eq 3 0, eq 5 0, eq 1 0, no 8]
#guard isUnsat fives [6, 7, 9]
#guard isSat fives [6, 9]
#guard isSat fives [7, 9]
#guard isUnsat [u "c", u "d", k 0, k 1, eq 2 3, no 4, eq 0 1] [5, 6]
#guard isUnsat [u "c", u "d", next 0, k 1, k 2, eq 1 2, eq 3 4, no 6] [5, 7]
-- A term that depends on a condition.
def either : List Node := [u "c", u "d", p, ⟨.ite, [2, 0, 1]⟩, eq 3 0, no 4, eq 3 1, no 6]
#guard isSat either [5]
#guard isUnsat either [2, 5]
#guard isUnsat either [5, 7]
-- With two values, three terms cannot all differ, and `next` changes both or keeps one.
def two : List Node :=
  [u "zero", u "one", eq 0 1, no 2, u "c", eq 4 0, eq 4 1, or 5 6, next 0, eq 8 0, eq 8 1, or 9 10,
    next 1, eq 12 0, eq 12 1, or 13 14, next 4, eq 16 4, no 17, next 16, eq 19 4, no 20, no 9, no 14]
#guard isSat two [3, 7, 11, 15, 18]
#guard isSat two [3, 7, 11, 15, 21]
#guard isUnsat two [3, 7, 11, 15, 22, 23, 17]
#guard isUnsat two [3, 7, 11, 15, 18, 21, 22, 23]
#guard isUnsat [u "zero", u "one", eq 0 1, no 2, times 0 1, times 1 0, eq 4 0, eq 4 1, or 6 7,
  eq 5 0, eq 5 1, or 9 10, eq 4 5, no 12, times 4 5, times 5 4, eq 14 15, no 16] [3, 8, 11, 13, 17, 6, 9]

/-- A row of disjunctions, each of which makes two terms equal over one of two others, or `p` is true.
There are `2 ^ n` ways to go through it. -/
def row (n : Nat) : List Node × List Nat := Id.run do
  let mut nodes := #[u "start", p, no 1]
  let mut asserts := [2]
  let mut last := 0
  for i in [0:n] do
    let k := nodes.size
    nodes := nodes ++ #[u s!"left{i}", u s!"right{i}", u s!"end{i}", eq last k, eq k (k + 2),
      eq last (k + 1), eq (k + 2) (k + 1), and (k + 3) (k + 4), and (k + 5) (k + 6), or (k + 7) (k + 8), or (k + 9) 1]
    asserts := (k + 10) :: asserts
    last := k + 2
  let k := nodes.size
  return ((nodes.push (eq 0 last)).push (no k) |>.toList, (k + 1) :: asserts)
#guard isUnsat (row 1).1 (row 1).2
#guard isUnsat (row 30).1 (row 30).2
#guard isSat (row 30).1 (row 30).2.dropLast

/-! ## Numbers -/

def n (name : String) : Node := ⟨.const name .int, []⟩
def r (name : String) : Node := ⟨.const name .real, []⟩
def int (k : Int) : Node := ⟨.int k, []⟩
def real (q : Rat) : Node := ⟨.real q, []⟩
def le (a b : Nat) : Node := ⟨.le, [a, b]⟩
def add (a b : Nat) : Node := ⟨.add, [a, b]⟩
def realLe (a b : Nat) : Node := ⟨.realLe, [a, b]⟩

/-- `x ≤ y`, `y ≤ z` and `z + k ≤ x`. -/
def cycle (k : Int) : List Node := [n "x", n "y", n "z", int k, le 0 1, le 1 2, add 2 3, le 6 0]
#guard isUnsat (cycle 1) [4, 5, 7]
#guard isSat (cycle 0) [4, 5, 7]
-- Two numbers are equal if neither is less.
#guard isUnsat (cycle 0 ++ [eq 0 2, no 8]) [4, 5, 7, 9]
#guard isSat (cycle 0 ++ [eq 0 2, no 8]) [4, 5, 9]
#guard isUnsat [n "x", n "y", eq 0 1, no 2, le 0 1, le 1 0] [3, 4, 5]

/-- `x + y = a` and `x - y = b`, and these are numbers of this sort. -/
def sumAndDifference (number : String → Node) (plus : Op) (value : Nat → Node) (a b : Nat) :
    List Node :=
  [number "x", number "y", number "d", ⟨plus, [0, 1]⟩, ⟨plus, [1, 2]⟩, value a, value b,
    eq 3 5, eq 4 0, eq 2 6]
-- `2 * x = 5` has a solution, but no integer.
#guard isSat (sumAndDifference n .add (int ·) 4 2) [7, 8, 9]
#guard isUnsat (sumAndDifference n .add (int ·) 4 1) [7, 8, 9]
#guard isSat (sumAndDifference r .realAdd (real ·) 4 1) [7, 8, 9]
-- Strict bounds on real numbers, between which there has to be room.
def between (a b : Rat) : List Node := [r "x", real a, real b, realLe 0 1, no 3, realLe 2 0, no 5]
#guard isSat (between 0 (1 / 1000)) [4, 6]
#guard isUnsat (between 0 0) [4, 6]

/-- A choice between numbers, whose condition is in no other term. -/
def numberOf (k : Int) : List Node := [p, int 7, int 0, ⟨.ite, [0, 1, 2]⟩, int k, eq 3 4]
#guard isSat (numberOf 7) [5]
#guard isSat (numberOf 0) [5]
#guard isUnsat (numberOf 3) [5]
-- What a choice is at least and at most does not depend on its condition.
#guard isUnsat [p, int 7, int 0, ⟨.ite, [0, 1, 2]⟩, q, ⟨.ite, [4, 1, 2]⟩, add 3 5, int 15, le 7 6] [8]

/-- A function of numbers. -/
def image (a : Nat) : Node := ⟨.apply "f" [.int] .int, [a]⟩
#guard isUnsat [n "x", n "y", image 0, image 1, le 0 1, le 1 0, eq 2 3, no 6] [4, 5, 7]
#guard isSat [n "x", n "y", image 0, image 1, le 0 1, eq 2 3, no 5] [4, 6]
-- If only one term is about `p`, the search leaves the comparison open, and `p` depends on it.
#guard isSat [p, n "x", int 0, le 1 2, eq 0 3] [4]
#guard isSat [p, n "x", int 0, le 1 2, eq 0 3, no 4] [5]
-- Numbers have a value if they are only arguments.
#guard isSat [n "x", int 5, ⟨.apply "g" [.int, .int] .bool, [0, 1]⟩] [2]
#guard isUnsat [n "x", int 5, ⟨.mod 3, [0]⟩, eq 2 1] [3]
#guard isSat [n "x", int 2, ⟨.mod 3, [0]⟩, eq 2 1, le 0 1, no 4] [3, 5]

/-- `n` steps, each of which is `1` or `2`. Together they are `sum`. -/
def steps (count : Nat) (sum : Int) : List Node × List Nat := Id.run do
  let mut nodes := #[n "start", int 1, int 2]
  let mut asserts := []
  let mut last := 0
  for i in [0:count] do
    let k := nodes.size
    nodes := nodes ++ #[n s!"step{i}", add last 1, add last 2, eq k (k + 1), eq k (k + 2), or (k + 3) (k + 4)]
    asserts := (k + 5) :: asserts
    last := k
  let k := nodes.size
  return ((nodes ++ #[int sum, add 0 k, eq last (k + 1)]).toList, (k + 2) :: asserts)
#guard isSat (steps 10 17).1 (steps 10 17).2
#guard isUnsat (steps 10 21).1 (steps 10 21).2
#guard answer (steps 10 9).1 (steps 10 9).2 (steps := 10000000) matches .unsat

/-! ## Products of integers

A solution gives a product any value, until there are facts about it. -/

/-- `x * y = k` for numbers `x` and `y` above `1`. -/
def factors (k : Int) : List Node × List Nat :=
  ([n "x", n "y", ⟨.mul, [0, 1]⟩, int k, eq 2 3, int 2, ⟨.le, [5, 0]⟩, ⟨.le, [5, 1]⟩], [4, 6, 7])
#guard isSat (factors 35).1 (factors 35).2
#guard isSat (factors 221).1 (factors 221).2
#guard isUnsat (factors 37).1 (factors 37).2
-- A square is not negative, although nothing is known about `x`.
#guard isUnsat [n "x", ⟨.mul, [0, 0]⟩, int (-1), ⟨.le, [1, 2]⟩] [3]
-- `x * x = 2 * (y * y)` has the solution `0`, but none with `x > 0` and `0 ≤ y ≤ 3`.
def root : List Node :=
  [n "x", n "y", ⟨.mul, [0, 0]⟩, ⟨.mul, [1, 1]⟩, int 2, ⟨.mul, [4, 3]⟩, eq 2 5, int 1, ⟨.le, [7, 0]⟩,
    int 0, ⟨.le, [9, 1]⟩, int 3, ⟨.le, [1, 11]⟩]
#guard isUnsat root [6, 8, 10, 12]
#guard isSat root [6, 10, 12]

-- `(x + 2) * (y - 3)` is a sum of products, and the order of factors does not matter.
#guard isUnsat [n "x", n "y", int 2, int (-3), add 0 2, add 1 3, ⟨.mul, [4, 5]⟩, ⟨.mul, [1, 0]⟩, ⟨.mul, [2, 1]⟩,
  ⟨.mul, [3, 0]⟩, add 7 8, int (-6), add 9 11, add 10 12, eq 6 13, ⟨.not, [14]⟩] [15]
#guard isUnsat [n "x", n "y", ⟨.mul, [1, 0]⟩, ⟨.mul, [0, 2]⟩, ⟨.mul, [0, 0]⟩, ⟨.mul, [4, 1]⟩, eq 3 5, ⟨.not, [6]⟩] [7]
-- `0 ≤ a ≤ b` and `0 ≤ c ≤ d` imply `a * c ≤ b * d`. This needs `b * c` or `a * d`.
def monotone : List Node :=
  [int 0, n "a", n "b", n "c", n "d", ⟨.le, [0, 1]⟩, ⟨.le, [1, 2]⟩, ⟨.le, [0, 3]⟩, ⟨.le, [3, 4]⟩,
    ⟨.mul, [1, 3]⟩, ⟨.mul, [2, 4]⟩, ⟨.le, [9, 10]⟩, ⟨.not, [11]⟩]
#guard isUnsat monotone [5, 6, 7, 8, 12]
#guard isSat monotone [5, 6, 8, 12]

/-! ## Sums of products

These need a reason that is about all values, because there is no end of values to try. -/

/-- The answer of this engine alone. -/
def alone (script : String) : List String :=
  Script.output (script ++ "(check-sat)") { engine := some "circuit" }

/-- A point `(x, y)` with `y < x` satisfies `c + a * x + b * y ≤ 0`. A sum of these two with the multipliers `u`
and `w` says that some number is not negative. -/
def farkas (number : String) : String := "(declare-const a Int) (declare-const b Int) (declare-const c Int)
  (declare-const x Int) (declare-const y Int) (declare-const u Int) (declare-const w Int)
  (assert (<= (+ c (* a x) (* b y)) 0)) (assert (< y x)) (assert (>= u 0)) (assert (>= w 0))
  (assert (= (* a u) w)) (assert (= (+ (* b u) w) 0)) (assert (> (+ (* c u) w) " ++ number ++ "))"
#guard alone (farkas "0") == ["unsat"]
#guard alone (farkas "7") == ["unsat"]
#guard alone (farkas "(- 1)") == ["sat"]
-- Without a sign for `u`, the sum is not known to be positive.
#guard alone ((farkas "0").replace "(assert (>= u 0))" "") == ["sat"]

/-- With `a = 1`, the products are `u * x ≥ 2 * u` and `u * x ≤ u`. With `a = 0`, the second one is `0 ≤ -u`. -/
def withValues (most : String) : String := "(declare-const a Int) (declare-const x Int) (declare-const u Int)
  (assert (<= 0 a " ++ most ++ ")) (assert (>= x 2)) (assert (>= u 1)) (assert (<= (* a u x) (* a u)))
  (assert (or (>= a 1) (<= u 0)))"
#guard alone (withValues "1") == ["unsat"]
#guard alone (withValues "3") == ["unsat"]
#guard alone ((withValues "1").replace "(>= x 2)" "(>= x 1)") == ["sat"]

/-! ## What the engine must not answer -/

-- Products of real numbers are left to the others.
#guard !Circuit.engine.handles { nodes := #[r "x", r "y", ⟨.realMul, [0, 1]⟩] }
#guard Circuit.engine.handles { nodes := #[r "x", ⟨.real 3, []⟩, ⟨.realMul, [0, 1]⟩] }
-- Nor does it start with a circuit that would not fit into memory.
#guard answer [x 100000, y 100000, binary .mul 100000 0 1, ⟨.eq, [2, 0]⟩] [3] matches .unknown _

/-! ## The search for clauses

It goes on when clauses are added. -/

/-- Whether a value satisfies the clauses. -/
def satisfies (value : ByteArray) (clauses : Array Clause) : Bool :=
  clauses.all fun c => c.any fun l => value.get! l == 1

/-- Search with the first clauses, then with each of the others too. -/
def answers (vars : Nat) (first : Array Clause) (others : List Clause) : List Bool :=
  let start := Session.start vars first 1000 true
  let next (s : Session) (all : Array Clause) : Session × Bool :=
    let (s, outcome) := s.search 1000
    (s, match outcome with | .model value => satisfies value all | _ => false)
  let (s, here) := next start first
  let (_, _, found) := others.foldl (init := (s, first, [here])) fun (s, all, found) c =>
    let (s, here) := next (s.add #[c]) (all.push c)
    (s, all.push c, here :: found)
  found.reverse

-- Also about variables that were eliminated, which clauses can mention later.
#guard answers 2 #[#[0, 2], #[1, 3]] [] == [true]
#guard answers 2 #[#[0, 2], #[1, 2]] [#[1], #[3]] == [true, true, false]
#guard answers 3 #[#[0, 2], #[1, 4], #[3, 4]] [#[1], #[2], #[5]] == [true, true, true, false]

/-! ## The checker

It must reject what does not follow, whatever a search claims. -/

/-- A problem of which nothing is known but its assertions. -/
def problem (nodes : List Node) (asserts : List Nat) : Problem :=
  { nodes := nodes.toArray, asserts := asserts.toArray }

/-- `p ∧ q`, as gate 3, with the clauses that say so. -/
def conjunction : Problem := problem [p, q, ⟨.and, [0, 1]⟩, ⟨.not, [2]⟩] [0, 1, 3]
def built : Array Step := #[.node 0, .node 1, .node 2]
def refutesIt (clauses : Array Clause) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  let t := Context.of conjunction
  refutes t (build t built) #[] clauses proof

#guard refutesIt #[#[2], #[4], #[6, 3, 5], #[7]] #[.addEmpty 5 #[1, 2, 3, 4]]
-- A step that is wrong, no steps, and a clause that does not hold.
#guard !refutesIt #[#[2], #[4], #[6, 3, 5], #[7]] #[.addEmpty 5 #[1, 3, 4]]
#guard !refutesIt #[#[2], #[4], #[6, 3, 5], #[7]] #[]
#guard !refutesIt #[#[2], #[3]] #[.addEmpty 3 #[1, 2]]

/-- The clauses of a fact about a problem, after some steps. -/
def factClauses (p : Problem) (steps : List Step) (fact : Fact) : Nat :=
  let t := Context.of p
  (fact.clauses t (build t steps.toArray)).length

def reads : Problem := problem twoReads.dropLast []
def readSteps : List Step := [.node 1, .node 2, .node 3, .node 4, .node 5]
-- Two clauses for each bit, but only if it is said when the indices are equal.
#guard factClauses (problem (twoReads ++ [⟨.eq, [1, 2]⟩]) []) (readSteps ++ [.node 11])
  (.congruence 3 4 [none, some 11] .wires) == 16
#guard factClauses reads readSteps (.congruence 3 4 [none, none] .wires) == 0
#guard factClauses reads readSteps (.congruence 3 4 [none, some 5] .wires) == 0
#guard factClauses reads readSteps (.congruence 3 4 [none] .wires) == 0
#guard factClauses reads readSteps (.congruence 1 2 [] .wires) == 0
-- One clause for each fact about terms of declared sorts, but only if it is right.
def terms : Problem := problem
  [u "c", u "d", u "e", eq 0 1, eq 2 1, eq 0 2, ⟨.distinct, [0, 1]⟩, ⟨.distinct, [0, 1, 0]⟩, p,
    ⟨.ite, [8, 0, 1]⟩, eq 9 0, next 0, next 1, eq 11 12, eq 11 2, eq 12 2, eq 12 0] []
def termSteps : List Step := [3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 16].map .node
def isFact (fact : Fact) : Bool := factClauses terms termSteps fact == 1
#guard isFact (.chain 0 [3, 4] 5)
#guard isFact (.chain 2 [4, 3] 5)
#guard !isFact (.chain 0 [3] 5)
#guard !isFact (.chain 0 [4, 3] 5)
#guard !isFact (.chain 1 [3, 4] 5)
#guard !isFact (.chain 0 [3, 4] 8)
#guard isFact (.apart 6 3)
#guard !isFact (.apart 6 5)
#guard !isFact (.apart 5 3)
#guard isFact (.repeated 7)
#guard !isFact (.repeated 6)
#guard isFact (.choice 9 10 true)
#guard !isFact (.choice 9 10 false)
#guard !isFact (.choice 9 3 true)
#guard isFact (.congruence 11 12 [some 3] (.equal 13))
#guard !isFact (.congruence 11 12 [some 4] (.equal 13))
#guard !isFact (.congruence 11 12 [none] (.equal 13))
#guard !isFact (.congruence 11 12 [some 3] (.equal 14))
#guard isFact (.congruence 11 12 [some 3] (.implied 14 15))
#guard !isFact (.congruence 11 12 [some 3] (.implied 15 14))
#guard !isFact (.congruence 11 12 [some 3] (.implied 14 16))
#guard !isFact (.congruence 11 12 [some 3] .wires)
-- Comparisons cannot be true together if sums of them say that `0 < 0`.
def compared : Problem := problem (cycle 1 ++ [eq 0 1, le 1 0, p, r "u", r "v", realLe 11 12, realLe 12 11]) []
def isAbout (fact : Fact) : Bool :=
  factClauses compared ([4, 5, 7, 8, 9, 10, 13, 14].map .node) fact == 1
def sum (l : List Nat) : Cover.Reason := .linear (l.map fun i => (1, .relation i true))
#guard isAbout (.cell [(4, true), (5, true), (7, true)] [sum [4, 5, 7]])
#guard !isAbout (.cell [(4, true), (5, true)] [sum [4, 5, 7]])
#guard !isAbout (.cell [(4, true), (5, true), (7, false)] [sum [4, 5, 7]])
#guard !isAbout (.cell [(4, true), (5, true), (7, true)] [sum [4, 5]])
#guard !isAbout (.cell [(4, true), (5, true), (7, true)] [])
#guard isAbout (.cell [(4, false), (9, false)] [sum [4, 9]])
#guard !isAbout (.cell [(4, true), (9, true)] [sum [4, 9]])
-- Integers are apart by `1` if they are not equal, and real numbers need not be.
#guard isAbout (.cell [(13, false), (14, false)] [.real [(1, .relation 13 true), (1, .relation 14 true)]])
#guard !isAbout (.cell [(13, true), (14, false)] [.real [(1, .relation 13 true), (1, .relation 14 true)]])
-- What an equation says about two comparisons, and nothing else.
#guard isAbout (.law 8 [(4, true), (8, false)])
#guard isAbout (.law 8 [(9, true), (8, false)])
#guard isAbout (.law 8 [(8, true), (4, false), (9, false)])
#guard !isAbout (.law 8 [(8, true), (4, false)])
#guard !isAbout (.law 8 [(4, false), (8, false)])
#guard !isAbout (.law 4 [(4, true), (8, false)])
-- The step says why a read is another term, and is ignored if that is not so.
def wires (p : Problem) (steps : List Step) (i : Nat) : Bool :=
  let t := Context.of p
  ((build t steps.toArray).wires i).isSome
def written : Problem := problem [a, x 8, y 8, write 0 1 2, read 3 1, read 3 2, read 0 2] []
#guard wires written [.node 2, .same 4 2 .written] 4
#guard !wires written [.node 2, .same 5 2 .written] 5
#guard !wires written [.node 2, .node 6, .same 5 6 .kept] 5
#guard !wires written [.node 2, .same 4 2 (.equation 0)] 4
def mirrored : Problem := problem [u "c", u "d", u "e", eq 0 1, eq 1 0, eq 2 0] []
#guard wires mirrored [.node 3, .same 4 3 .mirrored] 4
#guard !wires mirrored [.node 3, .same 5 3 .mirrored] 5

end EremosTests.Circuit
