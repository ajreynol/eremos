import Eremos.Solve

/-!
# Tests of the solver on problems

The theorems say that an answer is right. These tests are about what they leave
open: that there is an answer, and that a problem that is not well-formed gets none.
-/

namespace EremosTests.Solve

open Eremos

def isSat (p : Problem) : Bool := solve p matches .sat _
def isUnsat (p : Problem) : Bool := solve p matches .unsat
def isUnknown (p : Problem) : Bool := solve p matches .unknown _

def p : Node := .const .bool "p"
def x : Node := .const .int "x"

#guard isSat {}
#guard isSat ⟨#[.bool true], #[0]⟩
#guard isUnsat ⟨#[.bool false], #[0]⟩
#guard isSat ⟨#[p], #[0]⟩
#guard isUnsat ⟨#[p, .not 0], #[0, 1]⟩
#guard isUnsat ⟨#[p, .not 0, .and 0 1], #[2]⟩
#guard isSat ⟨#[p, .not 0, .or 0 1], #[2]⟩

-- x * x = 49, with x < 0 in the second and x = 50 in the third.
#guard isSat ⟨#[x, .mul 0 0, .int 49, .eq 1 2], #[3]⟩
#guard isSat ⟨#[x, .mul 0 0, .int 49, .eq 1 2, .int (-1), .le 0 4], #[3, 5]⟩
#guard isUnsat ⟨#[x, .mul 0 0, .int 49, .eq 1 2, .int 50, .eq 0 4], #[3, 5]⟩
-- A square is not negative, for any x.
#guard isUnsat ⟨#[x, .mul 0 0, .int (-1), .le 1 2], #[3]⟩

-- Constants of different sorts are different, even with one name.
#guard isSat ⟨#[.const .bool "c", .const .int "c", .int 0, .eq 1 2, .not 0], #[3, 4]⟩

-- Not well-formed: an assertion or a child that does not exist, a child that comes
-- later, wrong sorts, division by zero.
#guard isUnknown ⟨#[], #[0]⟩
#guard isUnknown ⟨#[.not 1], #[0]⟩
#guard isUnknown ⟨#[.not 0], #[0]⟩
#guard isUnknown ⟨#[.not 1, p], #[0]⟩
#guard isUnknown ⟨#[x], #[0]⟩
#guard isUnknown ⟨#[p, x, .eq 0 1], #[2]⟩
#guard isUnknown ⟨#[x, .div 0 0, .eq 0 1], #[2]⟩
-- Even if the ill-formed node is not used.
#guard isUnknown ⟨#[.bool false, .not 7], #[0]⟩

-- A limit on the steps gives `unknown`, not a wrong answer.
#guard solve ⟨#[.bool false], #[0]⟩ { steps := 0 } matches .unknown _

/-- An engine's model is checked, not believed. -/
def wrong : Engine := { name := "wrong", run := fun _ _ => .sat {} }

#guard runEngines ⟨#[p], #[0]⟩ {} [wrong] [] matches .unknown _
#guard runEngines ⟨#[p], #[0]⟩ {} [wrong, Cells.engine] [] matches .sat _

end EremosTests.Solve
