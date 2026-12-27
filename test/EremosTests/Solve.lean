import Eremos.Solve

/-!
# Tests of the solver on problems

The theorems say that an answer is right. These tests are about what they leave
open: that there is an answer, and that a problem that is not well-formed gets none.
-/

namespace EremosTests.Solve

open Eremos

def limits : Limits := { steps := 20000 }

def isSat (nodes : List Node) (asserts : List Nat) : Bool :=
  solve { nodes := nodes.toArray, asserts := asserts.toArray } limits matches .sat _
def isUnsat (nodes : List Node) (asserts : List Nat) : Bool :=
  solve { nodes := nodes.toArray, asserts := asserts.toArray } limits matches .unsat
def isUnknown (nodes : List Node) (asserts : List Nat) : Bool :=
  solve { nodes := nodes.toArray, asserts := asserts.toArray } limits matches .unknown _

def p : Node := ⟨.const "p" .bool, []⟩
def x : Node := ⟨.const "x" .int, []⟩
def y : Node := ⟨.const "y" .int, []⟩
def int (n : Int) : Node := ⟨.int n, []⟩
def bool (b : Bool) : Node := ⟨.bool b, []⟩

#guard isSat [] []
#guard isSat [bool true] [0]
#guard isUnsat [bool false] [0]
#guard isSat [p] [0]
#guard isUnsat [p, ⟨.not, [0]⟩] [0, 1]
#guard isUnsat [p, ⟨.not, [0]⟩, ⟨.and, [0, 1]⟩] [2]
#guard isSat [p, ⟨.not, [0]⟩, ⟨.or, [0, 1]⟩] [2]

-- x * x = 49, with x < 0 in the second and x = 50 in the third.
#guard isSat [x, ⟨.mul, [0, 0]⟩, int 49, ⟨.eq, [1, 2]⟩] [3]
#guard isSat [x, ⟨.mul, [0, 0]⟩, int 49, ⟨.eq, [1, 2]⟩, int (-1), ⟨.le, [0, 4]⟩] [3, 5]
#guard isUnsat [x, ⟨.mul, [0, 0]⟩, int 49, ⟨.eq, [1, 2]⟩, int 50, ⟨.eq, [0, 4]⟩] [3, 5]
-- A square is not negative, for any x.
#guard isUnsat [x, ⟨.mul, [0, 0]⟩, int (-1), ⟨.le, [1, 2]⟩] [3]

/-! Facts that relate terms, for which no bound on one term is enough. -/

-- x < y and y < x. Then x ≤ y and y ≤ x, which has a model.
#guard isUnsat [x, y, ⟨.le, [1, 0]⟩, ⟨.not, [2]⟩, ⟨.le, [0, 1]⟩, ⟨.not, [4]⟩] [3, 5]
#guard isSat [x, y, ⟨.le, [1, 0]⟩, ⟨.le, [0, 1]⟩] [2, 3]
-- x ≤ y, y ≤ x and x ≠ y.
#guard isUnsat [x, y, ⟨.le, [1, 0]⟩, ⟨.le, [0, 1]⟩, ⟨.eq, [0, 1]⟩, ⟨.not, [4]⟩] [2, 3, 5]
-- 2x = 2y + 1 has no solution in the integers, and has one in the rationals.
#guard isUnsat [x, y, int 2, ⟨.mul, [2, 0]⟩, ⟨.mul, [2, 1]⟩, int 1, ⟨.add, [4, 5]⟩,
  ⟨.eq, [3, 6]⟩] [7]
-- The value of (ite p x y) is x or y.
#guard isUnsat [p, x, y, ⟨.ite, [0, 1, 2]⟩, ⟨.eq, [3, 1]⟩, ⟨.eq, [3, 2]⟩, ⟨.or, [4, 5]⟩,
  ⟨.not, [6]⟩] [7]
-- x = 3 * (x div 3) + (x mod 3), and x mod 3 can be 2 but not 3.
#guard isUnsat [x, ⟨.div 3, [0]⟩, ⟨.mod 3, [0]⟩, int 3, ⟨.mul, [3, 1]⟩, ⟨.add, [4, 2]⟩,
  ⟨.eq, [0, 5]⟩, ⟨.not, [6]⟩] [7]
#guard isSat [x, ⟨.mod 3, [0]⟩, int 2, ⟨.eq, [1, 2]⟩] [3]

/-! Bit-vectors. No case can be found by trying all values. -/

def u : Node := ⟨.const "u" (.word 64), []⟩
def word (n : Nat) : Node := ⟨.word 64 n, []⟩

-- u + 1 = 0 has only the solution 2 ^ 64 - 1.
#guard isSat [u, word 1, ⟨.wordBinary .add 64, [0, 1]⟩, word 0, ⟨.eq, [2, 3]⟩] [4]
#guard isUnsat [u, word 1, ⟨.wordBinary .add 64, [0, 1]⟩, word 0, ⟨.eq, [2, 3]⟩,
  ⟨.wordLt, [0, 1]⟩] [4, 5]
-- 3 * u = 1 has a solution, and 2 * u = 1 has none.
#guard isSat [u, word 3, ⟨.wordBinary .mul 64, [1, 0]⟩, word 1, ⟨.eq, [2, 3]⟩] [4]
#guard isUnsat [u, word 2, ⟨.wordBinary .mul 64, [1, 0]⟩, word 1, ⟨.eq, [2, 3]⟩] [4]
-- (u & 1) > 1 is false for all values.
#guard isUnsat [u, word 1, ⟨.wordBinary .and 64, [0, 1]⟩, ⟨.wordLt, [1, 2]⟩] [3]
-- The low half of u is 5 and the high half is 7.
#guard isSat [u, ⟨.extract 31 0, [0]⟩, ⟨.word 32 5, []⟩, ⟨.eq, [1, 2]⟩, ⟨.extract 63 32, [0]⟩,
  ⟨.word 32 7, []⟩, ⟨.eq, [4, 5]⟩] [3, 6]
-- Arguments of different widths.
#guard isUnknown [u, ⟨.word 32 1, []⟩, ⟨.wordLt, [0, 1]⟩] [2]
#guard isUnsat [x, ⟨.mod 3, [0]⟩, int 3, ⟨.eq, [1, 2]⟩] [3]

-- Constants of different sorts are different, even with one name.
#guard isSat [⟨.const "c" .bool, []⟩, ⟨.const "c" .int, []⟩, int 0, ⟨.eq, [1, 2]⟩,
  ⟨.not, [0]⟩] [3, 4]

-- Not well-formed: an assertion or an argument that does not exist, an argument that
-- comes later, wrong sorts, a wrong number of arguments, division by zero.
#guard isUnknown [] [0]
#guard isUnknown [⟨.not, [1]⟩] [0]
#guard isUnknown [⟨.not, [0]⟩] [0]
#guard isUnknown [⟨.not, [1]⟩, p] [0]
#guard isUnknown [x] [0]
#guard isUnknown [p, x, ⟨.eq, [0, 1]⟩] [2]
#guard isUnknown [p, ⟨.and, [0]⟩] [1]
#guard isUnknown [p, ⟨.and, [0, 0, 0]⟩] [1]
#guard isUnknown [⟨.const "p" .bool, [0]⟩] [0]
#guard isUnknown [x, ⟨.div 0, [0]⟩, ⟨.eq, [0, 1]⟩] [2]
-- Even if the ill-formed node is not used.
#guard isUnknown [bool false, ⟨.not, [7]⟩] [0]

-- A limit on the steps gives `unknown`, not a wrong answer.
#guard solve { nodes := #[p, x, y, ⟨.le, [1, 2]⟩, ⟨.eq, [0, 3]⟩], asserts := #[4] } { steps := 0 } matches .unknown _

-- An engine that cannot do anything for a problem says so.
#guard Repair.engine.handles { nodes := #[x, y, ⟨.le, [0, 1]⟩], asserts := #[2] }
#guard !Repair.engine.handles { nodes := #[⟨.const "a" (.declared 0), []⟩] }
-- `4 ≤ x`, and a literal that is a string.
#guard !Repair.engine.handles { nodes := #[x, ⟨.int 4, []⟩, ⟨.le, [1, 0]⟩, ⟨.text (.literal []), []⟩], asserts := #[2] }

/-- Values of a datatype for nothing, or a value of the field and a truth value. -/
def values (field : Field) : List Val :=
  let block := .cons "O" (.cons .nil (.cons (.cons field (.cons .bool .nil)) .nil)) .nil
  if h : (block.has "O" && block.validIn block) = true then
    let d : Datatype := ⟨"O", block, h⟩
    let supply := ({} : Cover.Supply).add d
    (List.range 40).filterMap (supply.nth (.datatype d))
  else []

-- The values are different, and there are as many as there should be.
#guard (values (.word 2)).eraseDups.length == 9
#guard (values .int).eraseDups.length == 40
#guard (values (.inner "O")).eraseDups.length == 40
#guard (values (.inner "O")).all (·.proper {})

/-- An engine's model is checked, not believed. -/
def wrong : Engine := { name := "wrong", first _ := 1, run := fun _ _ => return .candidate {} }

#guard (runEngines { nodes := #[p], asserts := #[0] } limits none [wrong] []).result.1 matches .unknown _
#guard (runEngines { nodes := #[p], asserts := #[0] } limits none [wrong, Cover.engine] []).result.1 matches .sat _

/-! ## The checker

It must reject steps that do not refute the problem, whatever they claim. -/

open Cover

/-- `p` is false and `p` or `x ≤ y` holds, which has a model. -/
def satisfiable : Problem :=
  { nodes := #[p, ⟨.not, [0]⟩, x, y, ⟨.le, [2, 3]⟩, ⟨.or, [0, 4]⟩], asserts := #[1, 5] }

#guard !check satisfiable {} #[]
#guard !check satisfiable {} #[.learn [] []]
#guard !check satisfiable {} #[.learn [] [.node 1, .node 5, .node 4, .cover 0]]
#guard !check satisfiable {} #[.learn [(0, .bool true)] [.node 1, .node 5]]
#guard !check satisfiable {} #[.shrink (.cover 0), .shrink (.cover 7), .shrink (.node 99)]
-- x - y is at most 0 when x ≤ y, which contradicts nothing.
#guard !check satisfiable {} #[.learn [] [.node 1, .node 5, .linear [(1, .relation 4 true)]]]
#guard !check satisfiable {} #[.shrink (.linear [(1, .relation 4 true), (1, .bound 2 0 true)])]
-- Inequalities about a product x * y with 2 ≤ x and y ≤ 3: (x - 2) * (y - 3) ≤ 0.
def product : Problem := { nodes := #[x, y, ⟨.mul, [0, 1]⟩] }
def ofProduct (s : Source) : Option Linear :=
  inequality product product.sorts product.linears (#[.num (.atLeast 2), .num (.atMost 3)].getD · .any) s
#guard ofProduct (.corner 2 2 3 false true) == some ⟨-6, [(0, 3), (1, 2), (2, -1)]⟩
-- A weaker bound will do, but not a stronger one, nor one on the other side.
#guard ofProduct (.corner 2 1 4 false true) == some ⟨-4, [(0, 4), (1, 1), (2, -1)]⟩
#guard ofProduct (.corner 2 3 3 false true) == none
#guard ofProduct (.corner 2 2 2 false true) == none
#guard ofProduct (.corner 2 2 3 true true) == none
#guard ofProduct (.corner 1 2 3 false true) == none
-- The square of x is at least 5 * x - 6. A product of different terms is not a square.
#guard inequality { nodes := #[x, ⟨.mul, [0, 0]⟩] } #[] #[.term 0, .term 1] (fun _ => .any) (.square 1 2) ==
  some ⟨6, [(0, -5), (1, 1)]⟩
#guard ofProduct (.square 2 2) == none
-- A multiple needs an argument with one value.
#guard ofProduct (.multiple 2 2 true true) == none
#guard inequality product product.sorts product.linears (#[.any, .num (.point 5)].getD · .any)
  (.multiple 2 5 false false) == some ⟨0, [(0, -5), (2, 1)]⟩
-- The product of two inequalities: (x - 2) * (3 - y) ≥ 0. It needs the product of x and y.
#guard ofProduct (.times (.bound 0 2 false) (.bound 1 3 true) [2]) ==
  some ⟨-6, [(0, 3), (1, 2), (2, -1)]⟩
#guard ofProduct (.times (.bound 1 3 true) (.bound 0 2 false) [2]) ==
  some ⟨-6, [(0, 3), (1, 2), (2, -1)]⟩
#guard ofProduct (.times (.bound 0 2 false) (.bound 1 3 true) []) == none
#guard ofProduct (.times (.bound 0 2 false) (.bound 1 3 true) [0, 1]) == none
#guard ofProduct (.times (.bound 0 2 false) (.bound 0 2 false) [2]) == none
-- Both have to hold: x has no upper bound, and can be 2.
#guard ofProduct (.times (.bound 0 2 true) (.bound 1 3 true) [2]) == none
#guard ofProduct (.times (.bound 0 3 false) (.bound 1 3 true) [2]) == none
-- The bound is the one that is given, also if the domain has a better one: (x - 1) * (4 - y) ≥ 0.
#guard ofProduct (.times (.bound 0 1 false) (.bound 1 4 true) [2]) ==
  some ⟨-4, [(0, 4), (1, 1), (2, -1)]⟩
-- A cover that does hold can be learned, but refutes nothing.
#guard !check satisfiable {} #[.learn [(0, .bool false)] [.node 1], .shrink (.cover 0)]
#guard check { nodes := #[p, ⟨.not, [0]⟩], asserts := #[0, 1] } {} #[.shrink (.node 1)]

/-! ## Products -/

/-- Without the other engine. -/
def isCovered (nodes : List Node) (asserts : List Nat) : Bool :=
  solve { nodes := nodes.toArray, asserts := asserts.toArray } { steps := 200000, engine := some "cover" } matches .unsat
-- For words with one bit, `-1` is the same coefficient as `1`: `b = 0` and `b ≠ a - a`.
#guard isCovered [⟨.const "a" (.word 1), []⟩, ⟨.const "b" (.word 1), []⟩, ⟨.word 1 0, []⟩, ⟨.eq, [1, 2]⟩,
  ⟨.wordUnary .neg 1, [0]⟩, ⟨.wordBinary .add 1, [0, 4]⟩, ⟨.eq, [1, 5]⟩, ⟨.not, [6]⟩] [3, 7]

-- x ≥ 1 ∧ y ≥ 1 ∧ x * y < x + y - 1, where nothing has an upper bound
#guard isCovered [x, y, int 1, ⟨.le, [2, 0]⟩, ⟨.le, [2, 1]⟩, ⟨.mul, [0, 1]⟩, ⟨.add, [0, 1]⟩,
  ⟨.add, [5, 2]⟩, ⟨.le, [6, 7]⟩, ⟨.not, [8]⟩] [3, 4, 9]
-- x * x < x, where nothing has a bound
#guard isCovered [x, ⟨.mul, [0, 0]⟩, ⟨.le, [0, 1]⟩, ⟨.not, [2]⟩] [3]
-- x * y ≠ y * x
#guard isCovered [x, y, ⟨.mul, [0, 1]⟩, ⟨.mul, [1, 0]⟩, ⟨.eq, [2, 3]⟩, ⟨.not, [4]⟩] [5]
-- (x + y) * (x + -y) ≠ x * x + -(y * y)
def squares (last : List Nat) : List Node := [x, y, int (-1), ⟨.mul, [2, 1]⟩, ⟨.add, [0, 1]⟩,
  ⟨.add, [0, 3]⟩, ⟨.mul, [4, 5]⟩, ⟨.mul, [0, 0]⟩, ⟨.mul, [1, 1]⟩, ⟨.mul, [2, 8]⟩, ⟨.add, last⟩,
  ⟨.eq, [6, 10]⟩, ⟨.not, [11]⟩]
#guard isCovered (squares [7, 9]) [12]
-- With + (y * y) it holds.
#guard !isCovered (squares [7, 8]) [12]
-- x = 0 ∨ x = 1, y ≥ 0 and x * y > y
#guard isCovered [x, y, int 0, int 1, ⟨.eq, [0, 2]⟩, ⟨.eq, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.le, [2, 1]⟩,
  ⟨.mul, [0, 1]⟩, ⟨.le, [8, 1]⟩, ⟨.not, [9]⟩] [6, 7, 10]
-- With y < 0 instead it holds, for x = 0.
#guard !isCovered [x, y, int 0, int 1, ⟨.eq, [0, 2]⟩, ⟨.eq, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.le, [2, 1]⟩,
  ⟨.not, [7]⟩, ⟨.mul, [0, 1]⟩, ⟨.le, [9, 1]⟩, ⟨.not, [10]⟩] [6, 8, 11]

/-- `0` to `2` are x, y and z, `3` is `0`, and `4` and `5` are x * z and z * y. -/
def monotone (rest : List Node) : List Node :=
  [x, y, ⟨.const "z" .int, []⟩, int 0, ⟨.mul, [0, 2]⟩, ⟨.mul, [2, 1]⟩, ⟨.le, [0, 1]⟩, ⟨.le, [3, 2]⟩,
    ⟨.le, [4, 5]⟩, ⟨.not, [8]⟩] ++ rest
-- x ≤ y ∧ 0 ≤ z ∧ x * z > z * y
#guard isCovered (monotone []) [6, 7, 9]
-- For z < 0 it holds, and so it does if nothing is known of z.
#guard !isCovered (monotone [⟨.not, [7]⟩]) [6, 10, 9]
#guard !isCovered (monotone []) [6, 9]
-- x = y * z + w ∧ 0 ≤ w < y ∧ x div y ≠ z
def quotient : List Node :=
  [x, y, ⟨.const "z" .int, []⟩, ⟨.const "w" .int, []⟩, int 0, ⟨.mul, [1, 2]⟩, ⟨.add, [5, 3]⟩,
    ⟨.eq, [0, 6]⟩, ⟨.le, [4, 3]⟩, ⟨.le, [1, 3]⟩, ⟨.not, [9]⟩, ⟨.quotient, [0, 1]⟩, ⟨.eq, [11, 2]⟩,
    ⟨.not, [12]⟩]
#guard isCovered quotient [7, 8, 10, 13]
-- Without w < y it holds.
#guard !isCovered quotient [7, 8, 13]

/-! ## Functions -/

def a : Node := ⟨.const "a" (.declared 0), []⟩
def b : Node := ⟨.const "b" (.declared 0), []⟩
/-- A function from the declared sort to integers. -/
def f (t : Nat) : Node := ⟨.apply "f" [.declared 0] .int, [t]⟩
/-- A function from the declared sort to itself. -/
def g (t : Nat) : Node := ⟨.apply "g" [.declared 0] (.declared 0), [t]⟩

-- a = b ∧ f a + 1 ≤ f b
#guard isCovered [a, b, f 0, f 1, ⟨.eq, [0, 1]⟩, int 1, ⟨.add, [2, 5]⟩, ⟨.le, [6, 3]⟩] [4, 7]
-- Without a = b it can hold.
#guard !isCovered [a, b, f 0, f 1, ⟨.eq, [0, 1]⟩, int 1, ⟨.add, [2, 5]⟩, ⟨.le, [6, 3]⟩] [7]
-- g (g (g a)) = a ∧ g (g (g (g (g a)))) = a ∧ g a ≠ a
def cycle (last : Nat) : List Node :=
  [a, g 0, g 1, g 2, g 3, g 4, ⟨.eq, [3, 0]⟩, ⟨.eq, [last, 0]⟩, ⟨.eq, [1, 0]⟩, ⟨.not, [8]⟩]
#guard isCovered (cycle 5) [6, 7, 9]
#guard !isCovered (cycle 3) [6, 7, 9]
-- a ≠ a
#guard isCovered [a, ⟨.eq, [0, 0]⟩, ⟨.not, [1]⟩] [2]

-- What links say. Here 2 is `f a`, 3 is `f b`, 4 is `a = b`, and 5 and 6 are Booleans with
-- the value of 4.
def linked : Problem := { nodes := #[a, b, f 0, f 1, ⟨.eq, [0, 1]⟩, p,
  ⟨.const "q" .bool, []⟩, ⟨.ite, [5, 0, 1]⟩] }
def follows (links : List Link) (goal : Goal) (equal : Dom := .bool true) : Bool :=
  let get (i : Nat) : Dom := if 4 ≤ i ∧ i ≤ 6 then equal else .any
  !(goal.implied linked get (Eremos.links linked linked.sorts get links)).isEmpty
#guard follows [.equation 4, .congruence 2 3] (.same 2 3)
#guard follows [.equation 4] (.equation 4)
#guard follows [.branch 7] (.same 7 0)
#guard follows [.branch 7] (.same 7 1) (.bool false)
#guard follows [.value 5 6] (.same 5 6)
-- The equation is needed, and it has to be true.
#guard !follows [.congruence 2 3] (.same 2 3)
#guard !follows [.congruence 2 3, .equation 4] (.same 2 3)
#guard !follows [.equation 4, .congruence 2 3] (.same 2 3) (.bool false)
#guard !follows [.equation 4, .congruence 2 3] (.same 2 3) .any
#guard !follows [.branch 7] (.same 7 1)
#guard !follows [.equation 2] (.same 0 1)
-- Values of different sorts differ, and so do terms without a single value.
#guard !follows [.value 5 2] (.same 5 2)
#guard !follows [.value 5 6] (.same 5 6) .any
-- The factors of a product can be in the other order. Here 6 is `f a * f b`, 7 is `f b * f b`, and
-- 5 and 8 are `f a * x` and `x * f b`.
def factors : Problem := { nodes := #[a, b, f 0, f 1, x, ⟨.mul, [2, 4]⟩, ⟨.mul, [2, 3]⟩,
  ⟨.mul, [3, 3]⟩, ⟨.mul, [4, 3]⟩, ⟨.eq, [0, 1]⟩, ⟨.eq, [5, 8]⟩, ⟨.not, [10]⟩, ⟨.add, [4, 3]⟩] }
def sameFactors (links : List Link) (i j : Nat) : Bool :=
  let get (i : Nat) : Dom := if i == 9 then .bool true else .any
  !((Goal.same i j).implied factors get (Eremos.links factors factors.sorts get links)).isEmpty
#guard sameFactors [.equation 9, .congruence 2 3, .swapped 5 8] 5 8
#guard sameFactors [.equation 9, .congruence 2 3, .swapped 6 7] 6 7
#guard !sameFactors [.swapped 5 8] 5 8
#guard !sameFactors [.equation 9, .congruence 2 3, .congruence 5 8] 5 8
#guard !sameFactors [.equation 9, .congruence 2 3, .swapped 5 7] 5 7
-- A sum is not a product.
#guard !sameFactors [.equation 9, .congruence 2 3, .swapped 5 12] 5 12
-- a = b ∧ f a * x ≠ x * f b
#guard isCovered factors.nodes.toList [9, 11]
#guard !isCovered factors.nodes.toList [11]
-- The sides of an equation can also be in the other order. Here 9 is `a = b`, 13 is `f a = x` and
-- 14 is `x = f b`.
def sameEquations (links : List Link) (i j : Nat) : Bool :=
  let p := { factors with nodes := factors.nodes ++ #[⟨.eq, [2, 4]⟩, ⟨.eq, [4, 3]⟩] }
  let get (i : Nat) : Dom := if i == 9 then .bool true else .any
  !((Goal.same i j).implied p get (Eremos.links p p.sorts get links)).isEmpty
#guard sameEquations [.equation 9, .congruence 2 3, .swapped 13 14] 13 14
#guard !sameEquations [.swapped 13 14] 13 14
#guard !sameEquations [.equation 9, .congruence 2 3, .swapped 13 12] 13 12
-- Applications of different functions are not congruent.
#guard !follows [.equation 4, .congruence 2 0] (.same 2 0)

/-! ## Repairing an assignment -/

/-- Whether this engine finds a model, which it does not check itself. -/
def isRepaired (nodes : List Node) (asserts : List Nat) : Bool :=
  let p : Problem := { nodes := nodes.toArray, asserts := asserts.toArray }
  match (Repair.find p 100000).result with
  | some m => p.holds m
  | none => false

-- x * y = 391
#guard isRepaired [x, y, ⟨.mul, [0, 1]⟩, int 391, ⟨.eq, [2, 3]⟩] [4]
-- x * y = 6 ∧ x + y = -5
#guard isRepaired [x, y, ⟨.mul, [0, 1]⟩, int 6, ⟨.eq, [2, 3]⟩, ⟨.add, [0, 1]⟩, int (-5),
  ⟨.eq, [5, 6]⟩] [4, 7]
-- Bounds with a coefficient: 3 * x ≤ -7 and ¬ (3 * x ≤ -10)
#guard isRepaired [x, int 3, ⟨.mul, [1, 0]⟩, int (-7), ⟨.le, [2, 3]⟩, int (-10), ⟨.le, [2, 5]⟩,
  ⟨.not, [6]⟩] [4, 7]
-- x mod 7 = 5 ∧ x div 7 = -3
#guard isRepaired [x, ⟨.mod 7, [0]⟩, int 5, ⟨.eq, [1, 2]⟩, ⟨.div 7, [0]⟩, int (-3),
  ⟨.eq, [4, 5]⟩] [3, 6]
-- (if p then x else y) = 3 ∧ (p = (x = y)) ∧ ¬ (x = 0 ∨ y = 0)
#guard isRepaired [p, x, y, ⟨.ite, [0, 1, 2]⟩, int 3, ⟨.eq, [3, 4]⟩, ⟨.eq, [1, 2]⟩, ⟨.eq, [0, 6]⟩,
  int 0, ⟨.eq, [1, 8]⟩, ⟨.eq, [2, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩] [5, 7, 12]
-- u + v = 0 ∧ u ≠ 0 for bit-vectors
#guard isRepaired [⟨.const "u" (.word 8), []⟩, ⟨.const "v" (.word 8), []⟩,
  ⟨.wordBinary .add 8, [0, 1]⟩, ⟨.word 8 0, []⟩, ⟨.eq, [2, 3]⟩, ⟨.eq, [0, 3]⟩, ⟨.not, [5]⟩] [4, 6]
-- It gives up if there is no model: x * x = 2.
#guard (Repair.engine.run { nodes := #[x, ⟨.mul, [0, 0]⟩, int 2, ⟨.eq, [1, 2]⟩], asserts := #[3] } limits).result
  matches .unknown _
-- An engine can be chosen, and an engine that gives up does not stop the next one.
#guard solve { nodes := #[p, ⟨.not, [0]⟩], asserts := #[0, 1] } { limits with engine := some "repair" }
  matches .unknown _
#guard solve { nodes := #[p, ⟨.not, [0]⟩], asserts := #[0, 1] } { limits with engine := some "cover" } matches .unsat
#guard solve { nodes := #[p, ⟨.not, [0]⟩], asserts := #[0, 1] } limits matches .unsat

/-! ## Added terms -/

def v : Node := ⟨.const "v" (.word 64), []⟩

/-- The axioms of a problem with the terms that they need. -/
def axiomsFor (nodes : List Node) : List Cover :=
  let g := ((Graph.addTerms 0).run (.ofProblem { nodes := nodes.toArray })).2
  ((g.axioms { nodes := g.nodes } 0).map (·.1)).toList

/-- The covers that an axiom gives in a problem. -/
def coversOf (p : Problem) (index : Index) (a : Axiom) : List Cover :=
  a.covers p p.tables index none

#guard axiomsFor [x, y, ⟨.eq, [0, 1]⟩] ==
  [[(2, .bool true), (3, .bool false), (4, .bool false)],
    [(3, .bool true), (2, .bool false)], [(4, .bool true), (2, .bool false)]]
-- Equality of Booleans has no comparisons to add.
#guard axiomsFor [p, ⟨.eq, [0, 0]⟩] == []
-- An added comparison for each order of two bit-vectors.
#guard axiomsFor [u, v, ⟨.eq, [0, 1]⟩] ==
  [[(2, .bool true), (3, .bool true), (4, .bool true)],
    [(3, .bool false), (2, .bool false)], [(4, .bool false), (2, .bool false)],
   [(2, .bool true), (5, .num (.atLeast 1))], [(2, .bool false), (5, .num (.point 0))]]
-- The remainder equals the added term 5, which is x + -3 * (x div 3).
#guard axiomsFor [x, ⟨.mod 3, [0]⟩] == [[(6, .bool true)]]
-- x * (y + 1) is x * y + x, which are the added terms.
#guard axiomsFor [x, y, int 1, ⟨.add, [1, 2]⟩, ⟨.mul, [0, 3]⟩] == [[(8, .bool true)]]
-- A product of terms needs no other.
#guard axiomsFor [x, y, ⟨.mul, [1, 0]⟩] == []
-- `0 ≤ x mod y` unless `y = 0`, and the quotient by a literal is that of the other operator.
#guard axiomsFor [x, y, ⟨.remainder, [0, 1]⟩] ⊇ [
  [(1, .num (.atMost 0)), (2, .num (.atLeast 0))], [(1, .num (.atLeast 0)), (2, .num (.atLeast 0))]]
#guard (coversOf { nodes := #[x, int 8, ⟨.quotient, [0, 1]⟩, ⟨.div 8, [0]⟩, ⟨.eq, [2, 3]⟩] }
  (.ofList [(⟨.div 8, [0]⟩, 3), (⟨.eq, [2, 3]⟩, 4)]) (.node 2)) == [[(4, .bool true)]]
#guard (coversOf { nodes := #[x, int 0, ⟨.quotient, [0, 1]⟩, ⟨.div 8, [0]⟩, ⟨.eq, [2, 3]⟩] }
  (.ofList [(⟨.div 8, [0]⟩, 3), (⟨.eq, [2, 3]⟩, 4)]) (.node 2)).isEmpty
-- An index that is wrong gives no axioms, rather than wrong ones.
#guard (coversOf { nodes := #[x, y, ⟨.eq, [0, 1]⟩, ⟨.le, [0, 1]⟩] }
  (.ofList [(⟨.le, [0, 1]⟩, 3), (⟨.le, [1, 0]⟩, 3)]) (.node 2)).isEmpty

/-- A sum of words `x + y` of width 64, and a claim that it is a remainder by `2 ^ k`. -/
def sumOfWords (k : Nat) : Problem := { nodes := #[u, v, ⟨.wordBinary .add 64, [0, 1]⟩,
  ⟨.wordToInt, [2]⟩, ⟨.wordToInt, [0]⟩, ⟨.wordToInt, [1]⟩, ⟨.add, [4, 5]⟩,
  ⟨.mod (2 ^ k : Nat), [6]⟩, ⟨.eq, [3, 7]⟩] }

#guard (coversOf (sumOfWords 64) {} (.node 8)).contains [(8, .bool true)]
#guard (coversOf (sumOfWords 63) {} (.node 8)).isEmpty
#guard (coversOf (sumOfWords 65) {} (.node 8)).isEmpty

/-! ## Models that are given -/

/-- `c`, `x = c` and `∀ x, x = c`, with `f c`, `f c = c`, and nodes that a certificate can have:
that the quantifier is false, and that this or `false` is. -/
def everything : Problem :=
  let s : Srt := .declared 0
  { nodes := #[⟨.const "c" s, []⟩, ⟨.var 0 s, []⟩, ⟨.eq, [1, 0]⟩, ⟨.forall 0 s, [2]⟩,
      ⟨.apply "f" [s] s, [0]⟩, ⟨.eq, [4, 0]⟩, bool false, ⟨.not, [3]⟩, ⟨.or, [7, 6]⟩]
    asserts := #[3] }

/-- A model in which the sort has `size` values, and all symbols have the first one. -/
def modelOf (size : Option Nat) : Model :=
  { sizes := (size.map fun n => .ofList [(0, n)]).getD {}
    tables := .ofList [
      ({ name := "c", params := [], result := .declared 0 }, { default := .element 0 0 }),
      ({ name := "f", params := [.declared 0], result := .declared 0 },
        { default := .element 0 0 })] }

/-- The covers for an axiom about such a model. -/
def coversIn (size : Option Nat) (a : Axiom) : List Cover :=
  let m := modelOf size
  a.covers everything everything.tables {} (some { model := m, values := everything.values m })

#guard (modelOf (some 1)).proper
#guard !(modelOf (some 0)).proper
-- The value of an equation, and what the table says of an application.
#guard coversIn none (.value 5) == [[(5, .bool true)]]
#guard coversIn none (.default 5 []) == [[(5, .bool true)]]
-- The sort has one value, which is `c`, so that some equation with all of its values is true.
#guard coversIn (some 1) (.finite 4 [5]) == [[(5, .bool true)]]
-- One equation is not enough for two values, and no number of them is without a size.
#guard coversIn (some 2) (.finite 4 [5]) == []
#guard coversIn none (.finite 4 [5]) == []
-- Without a model, nothing is known.
#guard coversOf everything {} (.value 5) == []

-- The quantifier holds if the sort has one value, and a certificate needs that model.
#guard match solve everything limits with
  | .sat m => m.sizes[0]? == some 1
  | _ => false
#guard denies everything [3] 8
#guard !denies everything [3] 7
#guard !denies everything [5] 8
-- Without steps, a certificate shows nothing.
#guard !({ nodes := #[], index := {}, open_ := [3], root := 8, steps := #[] } : Certificate).check
  everything (modelOf (some 1))
-- An assertion that is neither true in the model nor denied.
#guard !({ nodes := #[], index := {}, open_ := [], root := 6, steps := #[] } : Certificate).check
  everything (modelOf (some 1))

/-! ## Quantifiers -/

/-- `a`, `f x`, `P (f x)`, `∀ x, P (f x)`, `f a`, `P (f a)`, `P a`, and the witness for the
quantifier with its instance. -/
def quantified : Problem :=
  let s : Srt := .declared 0
  let f : Op := .apply "f" [s] s
  let P : Op := .apply "P" [s] .bool
  { nodes := #[⟨.const "a" s, []⟩, ⟨.var 0 s, []⟩, ⟨f, [1]⟩, ⟨P, [2]⟩, ⟨.forall 0 s, [3]⟩, ⟨f, [0]⟩,
    ⟨P, [5]⟩, ⟨P, [0]⟩, ⟨.witness 0 s, [3]⟩, ⟨f, [8]⟩, ⟨P, [9]⟩, ⟨.const "n" .int, []⟩] }

#guard quantified.wellFormed

def instanceOf (terms : List Nat) (result : Nat) (pairs : List (Nat × Nat)) : List Cover :=
  coversOf quantified {} (.instance { quantifier := 4, terms, result, pairs })

#guard instanceOf [0] 6 [(1, 0), (2, 5), (3, 6)] == [[(4, .bool false), (6, .bool true)]]
#guard instanceOf [8] 10 [(1, 8), (2, 9), (3, 10)] ==
  [[(4, .bool false), (10, .bool true)], [(4, .bool true), (10, .bool false)]]
-- The result has to be the instance: with the same function, for the same term, and whole.
#guard instanceOf [0] 7 [(1, 0), (2, 5), (3, 6)] == []
#guard instanceOf [0] 7 [(1, 0), (2, 0), (3, 7)] == []
#guard instanceOf [0] 10 [(1, 8), (2, 9), (3, 10)] == []
#guard instanceOf [0] 6 [(2, 5), (3, 6)] == []
#guard instanceOf [0] 3 [(1, 1), (2, 2), (3, 3)] == []
-- A term of another sort, one with a variable, too many terms, and none.
#guard instanceOf [11] 6 [(1, 11), (2, 5), (3, 6)] == []
#guard instanceOf [1] 3 [(1, 1), (2, 2), (3, 3)] == []
#guard instanceOf [0, 0] 6 [(1, 0), (2, 5), (3, 6)] == []
#guard instanceOf [] 4 [(4, 4)] == []

/-- `n`, `∀ x, ∃ y, y = x + n` as nested quantifiers, and the instance for `n`. The inner
variable has another level, so that it is never captured. -/
def nested : Problem :=
  { nodes := #[⟨.const "n" .int, []⟩, ⟨.var 0 .int, []⟩, ⟨.var 1 .int, []⟩, ⟨.add, [1, 0]⟩,
    ⟨.eq, [2, 3]⟩, ⟨.not, [4]⟩, ⟨.forall 1 .int, [5]⟩, ⟨.not, [6]⟩, ⟨.forall 0 .int, [7]⟩,
    ⟨.add, [0, 0]⟩, ⟨.eq, [2, 9]⟩, ⟨.not, [10]⟩, ⟨.forall 1 .int, [11]⟩, ⟨.not, [12]⟩] }

#guard coversOf nested {} (.instance { quantifier := 8, terms := [0], result := 13, pairs :=
  [(2, 2), (1, 0), (0, 0), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13)] }) ==
    [[(8, .bool false), (13, .bool true)]]
#guard nested.free.getD 7 [] == [(0, .int)] && nested.free.getD 13 [] == []

/-! ## Datatypes -/

/-- The datatype with a name in a block, or one with a single value if the block is wrong. -/
def datatype (name : String) (block : Block) : Datatype :=
  if h : (block.has name && block.validIn block) = true then ⟨name, block, h⟩
  else ⟨"error", .cons "error" (.cons .nil .nil) .nil, by simp [Block.has, Block.find,
    Block.validIn, Constructors.valid, Fields.valid, Constructors.grounded, Fields.grounded]⟩

/-- Lists of integers: `nil`, and `cons` with a number and a list. -/
def list : Datatype :=
  datatype "L" (.cons "L" (.cons .nil (.cons (.cons .int (.cons (.inner "L") .nil)) .nil)) .nil)

#guard list.size == 2
-- A block has to have values, and to declare what it refers to.
#guard (datatype "L" (.cons "L" (.cons (.cons (.inner "L") .nil) .nil) .nil)).name == "error"
#guard (datatype "L" (.cons "L" (.cons .nil (.cons (.cons (.inner "M") .nil) .nil)) .nil)).name ==
  "error"
#guard (datatype "M" (.cons "L" (.cons .nil .nil) .nil)).name == "error"
#guard list.fields 0 == some []
#guard list.fields 1 == some [.int, .datatype list]
#guard list.fields 2 == none

/-- `a`, `b`, their fields, what `cons` builds from those of `a`, and `a` equals that. -/
def unfolded (first second : Nat) : Problem := { nodes := #[⟨.const "a" (.datatype list), []⟩,
  ⟨.const "b" (.datatype list), []⟩, ⟨.select list 1 0, [0]⟩, ⟨.select list 1 1, [0]⟩,
  ⟨.select list 1 0, [1]⟩, ⟨.construct list 1, [first, second]⟩, ⟨.eq, [0, 5]⟩] }

#guard (unfolded 2 3).wellFormed && (unfolded 2 0).wellFormed
#guard !(unfolded 3 2).wellFormed && !(unfolded 2 2).wellFormed
#guard (coversOf (unfolded 2 3) {} (.node 6)).contains [(6, .bool true), (0, .oneOf 2 1)]
-- The fields have to be those of `a`, and all of them.
#guard (coversOf (unfolded 4 3) {} (.node 6)).isEmpty
#guard (coversOf (unfolded 2 0) {} (.node 6)).isEmpty
#guard (coversOf (unfolded 2 1) {} (.node 6)).isEmpty

/-- `a`, `b`, `n`, `cons n b`, `cons n a`, and equations: `a = cons n b` and `b = cons n a`. -/
def circular : Problem := { nodes := #[⟨.const "a" (.datatype list), []⟩,
  ⟨.const "b" (.datatype list), []⟩, ⟨.const "n" .int, []⟩, ⟨.construct list 1, [2, 1]⟩,
  ⟨.construct list 1, [2, 0]⟩, ⟨.eq, [0, 3]⟩, ⟨.eq, [1, 4]⟩] }
def contained (links : List Link) (terms : List (Nat × Nat)) : List (Nat × Dom) :=
  (Goal.cycle terms).implied circular (fun _ => .any) (Eremos.links circular circular.sorts
    (fun i => if i ≥ 5 then .bool true else .any) links)

#guard contained [.equation 5, .equation 6] [(3, 1), (4, 1)] == [(3, .empty)]
#guard contained [.equation 5, .equation 6] [(4, 1), (3, 1)] == [(4, .empty)]
-- Both equations are needed, and the list that is an argument.
#guard contained [.equation 5] [(3, 1), (4, 1)] == []
#guard contained [.equation 6] [(3, 1), (4, 1)] == []
#guard contained [.equation 5, .equation 6] [(3, 0), (4, 1)] == []
#guard contained [.equation 5, .equation 6] [(3, 1)] == []
#guard contained [.equation 5, .equation 6] [(3, 2), (4, 1)] == []
#guard contained [.equation 5, .equation 6] [] == []
-- Only a constructor contains its arguments.
#guard contained [.equation 5, .equation 6] [(0, 1), (3, 1)] == []

#guard (Dom.oneOf 3 5).facts == [.oneOf 3 5]
#guard (Dom.oneOf 3 1).facts == [.oneOf 3 5, .oneOf 3 3]
#guard (Dom.oneOf 3 5).complement (.oneOf 3 4) == .oneOf 3 1
#guard ((Dom.oneOf 3 5).meet (.oneOf 3 2)).isEmpty
#guard ((Dom.oneOf 3 5).meet .empty).isEmpty
#guard (Dom.oneOf 3 4).single? == some (.constructor 2) && (Dom.oneOf 3 5).single? == none

/-! ## Bit-vectors, which are too wide to try all values -/

-- (u & v) > u, u > (u | v), (u mod v) > u and (u >> v) > u
#guard isUnsat [u, v, ⟨.wordBinary .and 64, [0, 1]⟩, ⟨.wordLt, [0, 2]⟩] [3]
#guard isUnsat [u, v, ⟨.wordBinary .or 64, [0, 1]⟩, ⟨.wordLt, [2, 0]⟩] [3]
#guard isUnsat [u, v, ⟨.wordBinary .urem 64, [0, 1]⟩, ⟨.wordLt, [0, 2]⟩] [3]
#guard isUnsat [u, v, ⟨.wordBinary .lshr 64, [0, 1]⟩, ⟨.wordLt, [0, 2]⟩] [3]
-- (u & v) < u
#guard isSat [u, v, ⟨.wordBinary .and 64, [0, 1]⟩, ⟨.wordLt, [2, 0]⟩] [3]
-- u < v ∧ v < u
#guard isUnsat [u, v, ⟨.wordLt, [0, 1]⟩, ⟨.wordLt, [1, 0]⟩] [2, 3]
-- (u + 4) - u ≠ 4, and u + 4 < u, which holds if the sum wraps
#guard isUnsat [u, ⟨.word 64 4, []⟩, ⟨.wordBinary .add 64, [0, 1]⟩, ⟨.wordUnary .neg 64, [0]⟩,
  ⟨.wordBinary .add 64, [2, 3]⟩, ⟨.eq, [4, 1]⟩, ⟨.not, [5]⟩] [6]
#guard isSat [u, ⟨.word 64 4, []⟩, ⟨.wordBinary .add 64, [0, 1]⟩, ⟨.wordLt, [2, 0]⟩] [3]

/-! ## Bit-vectors that are equal bit by bit -/

-- u & (2 ^ 31 - 1) ≠ u mod 2 ^ 31
#guard isUnsat [u, word (2 ^ 31 - 1), word (2 ^ 31), ⟨.wordBinary .and 64, [0, 1]⟩,
  ⟨.wordBinary .urem 64, [0, 2]⟩, ⟨.eq, [3, 4]⟩, ⟨.not, [5]⟩] [6]
#guard isSat [u, word (2 ^ 31 - 1), word (2 ^ 32), ⟨.wordBinary .and 64, [0, 1]⟩,
  ⟨.wordBinary .urem 64, [0, 2]⟩, ⟨.eq, [3, 4]⟩, ⟨.not, [5]⟩] [6]
-- u & 255 = 0 and u & ~255 ≠ u
#guard isUnsat [u, word 255, ⟨.wordBinary .and 64, [0, 1]⟩, word 0, ⟨.eq, [2, 3]⟩,
  ⟨.wordUnary .not 64, [1]⟩, ⟨.wordBinary .and 64, [0, 5]⟩, ⟨.eq, [6, 0]⟩, ⟨.not, [7]⟩] [4, 8]
-- d < 512 and ((c * 512) | d) ≠ c * 512 + d
#guard isUnsat [⟨.const "c" (.word 16), []⟩, ⟨.const "d" (.word 16), []⟩, ⟨.word 16 512, []⟩,
  ⟨.wordLt, [1, 2]⟩, ⟨.wordBinary .mul 16, [0, 2]⟩, ⟨.wordBinary .or 16, [4, 1]⟩,
  ⟨.wordBinary .add 16, [4, 1]⟩, ⟨.eq, [5, 6]⟩, ⟨.not, [7]⟩] [3, 8]

/-- `u << k`, `u * n` and `u xor v`, with equations between them. -/
def shifted (k n : Nat) : Problem := { nodes := #[u, v, word k, word n,
  ⟨.wordBinary .shl 64, [0, 2]⟩, ⟨.wordBinary .mul 64, [0, 3]⟩, ⟨.eq, [4, 5]⟩,
  ⟨.wordBinary .xor 64, [0, 1]⟩, ⟨.eq, [0, 1]⟩, ⟨.eq, [1, 0]⟩] }

-- Sums that are the same modulo `2 ^ 64`.
#guard coversOf (shifted 24 (2 ^ 24)) {} (.node 6) == [[(6, .bool true)]]
#guard coversOf (shifted 24 (2 ^ 25)) {} (.node 6) == []
-- The difference has to be there, with the arguments in the same order.
#guard coversOf (shifted 1 2) (.ofList [(⟨.wordBinary .xor 64, [0, 1]⟩, 7)]) (.node 8) ==
  [[(8, .bool true), (7, .num (.atLeast 1))], [(8, .bool false), (7, .num (.point 0))]]
#guard coversOf (shifted 1 2) (.ofList [(⟨.wordBinary .xor 64, [0, 1]⟩, 7)]) (.node 9) == []
#guard coversOf (shifted 1 2) (.ofList [(⟨.wordBinary .xor 64, [0, 1]⟩, 6)]) (.node 8) == []

/-! ## Splitting -/

/-- The number of levels after a split of a word that has the domain `d`, if there is no
conflict. -/
def split (d by_ : Dom) : Option Nat :=
  let problem : Problem := { nodes := #[u] }
  let graph := Graph.ofProblem problem
  let ctx : Context := {
    graph, problem, added := 1, rich := true, sorts := graph.sorts
    gates := { gates := #[0], users := #[#[]] } }
  let s := ((guess 0 by_).run ctx |>.run { ({} : Search) with
    doms := #[d], root := #[d], truth := .mk #[isOther], last := #[0], changes := #[0]
    waiting := #[false] }).2
  if s.conflict.isNone then some s.levels.size else none

#guard split (.num ⟨some 1, some 9⟩) (.num (.atMost 4)) == some 1
-- The bits say that the word is 1, and the bounds that it is at least 2. A split outside of the
-- bounds refutes nothing.
#guard split (.num ⟨some 2, some 9⟩ ⟨1, 2 ^ 65 - 2⟩) (.num (.atMost 0)) == some 0

/-! ## Bounds of a variable in the simplex -/

/-- A variable with `1 ≤ x`, and then with `x ≤ h` too. -/
def bounded (h : Limit) : Simplex :=
  (({} : Simplex).addVar.2.setBound 0 true ⟨1, false⟩).setBound 0 false h

#guard (bounded ⟨5, false⟩).value[0]! == 1
-- The bounds contradict each other. The value still has to be right for the first one, because
-- nothing looks at it again when the second one is removed.
#guard !{ bounded ⟨0, false⟩ with hi := #[none] }.outOfBounds 0
#guard ((bounded ⟨5, false⟩).setBound 0 true ⟨3, false⟩).value[0]! == 3
-- A real variable that has to be more than 3 is 3 and a small amount.
#guard (((({} : Simplex).addVar true).2.setBound 0 true ⟨3, true⟩).settle.valueAt 0) > 3

/-! ## Comparisons whose terms cancel out -/

/-- `x + 1`, `1 + x` and `x + 3`, and the same for a bit-vector, with a relation. -/
def cancelled (n : Node) : Problem := { nodes := #[⟨.const "x" .int, []⟩, ⟨.int 1, []⟩, ⟨.int 3, []⟩,
  ⟨.add, [0, 1]⟩, ⟨.add, [1, 0]⟩, ⟨.add, [0, 2]⟩,
  u, word 1, word 3, ⟨.wordBinary .add 64, [6, 7]⟩, ⟨.wordBinary .add 64, [6, 8]⟩, n] }

#guard coversOf (cancelled ⟨.le, [3, 4]⟩) {} (.node 11) == [[(11, .bool true)]]
#guard coversOf (cancelled ⟨.le, [3, 5]⟩) {} (.node 11) == [[(11, .bool true)]]
#guard coversOf (cancelled ⟨.le, [5, 3]⟩) {} (.node 11) == [[(11, .bool false)]]
#guard coversOf (cancelled ⟨.eq, [3, 4]⟩) {} (.node 11) == [[(11, .bool true)]]
#guard coversOf (cancelled ⟨.eq, [3, 5]⟩) {} (.node 11) == [[(11, .bool false)]]
#guard coversOf (cancelled ⟨.le, [0, 1]⟩) {} (.node 11) == []
#guard coversOf (cancelled ⟨.wordLt, [6, 6]⟩) {} (.node 11) == [[(11, .bool false)]]
#guard coversOf (cancelled ⟨.eq, [9, 10]⟩) {} (.node 11) == [[(11, .bool false)]]
-- `u + 1 < u + 3` depends on whether a sum wraps.
#guard coversOf (cancelled ⟨.wordLt, [9, 10]⟩) {} (.node 11) == []

end EremosTests.Solve
