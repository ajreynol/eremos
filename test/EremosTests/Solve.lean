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
  solve ⟨nodes.toArray, asserts.toArray⟩ limits matches .sat _
def isUnsat (nodes : List Node) (asserts : List Nat) : Bool :=
  solve ⟨nodes.toArray, asserts.toArray⟩ limits matches .unsat
def isUnknown (nodes : List Node) (asserts : List Nat) : Bool :=
  solve ⟨nodes.toArray, asserts.toArray⟩ limits matches .unknown _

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
#guard solve ⟨#[p, x, y, ⟨.le, [1, 2]⟩, ⟨.eq, [0, 3]⟩], #[4]⟩ { steps := 0 } matches .unknown _

/-- An engine's model is checked, not believed. -/
def wrong : Engine := { name := "wrong", run := fun _ _ => .sat {} }

#guard runEngines ⟨#[p], #[0]⟩ limits [wrong] [] matches .unknown _
#guard runEngines ⟨#[p], #[0]⟩ limits [wrong, Cover.engine] [] matches .sat _

/-! ## The checker

It must reject steps that do not refute the problem, whatever they claim. -/

open Cover

/-- `p` is false and `p` or `x ≤ y` holds, which has a model. -/
def satisfiable : Problem :=
  ⟨#[p, ⟨.not, [0]⟩, x, y, ⟨.le, [2, 3]⟩, ⟨.or, [0, 4]⟩], #[1, 5]⟩

#guard !check satisfiable #[]
#guard !check satisfiable #[.learn [] []]
#guard !check satisfiable #[.learn [] [.node 1, .node 5, .node 4, .cover 0]]
#guard !check satisfiable #[.learn [(0, .bool true)] [.node 1, .node 5]]
#guard !check satisfiable #[.shrink (.cover 0), .shrink (.cover 7), .shrink (.node 99)]
-- A cover that does hold can be learned, but refutes nothing.
#guard !check satisfiable #[.learn [(0, .bool false)] [.node 1], .shrink (.cover 0)]
#guard check ⟨#[p, ⟨.not, [0]⟩], #[0, 1]⟩ #[.shrink (.node 1)]

end EremosTests.Solve
