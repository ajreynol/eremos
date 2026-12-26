import Eremos.Cover.Engine

/-!
# Tests of models with roots

A certificate says how to find a model whose values are roots of polynomials. The theorems say that an
accepted certificate is right. These tests are about which ones are accepted.
-/

namespace EremosTests.Roots

open Eremos Eremos.Roots

/-- `x * x = 2` and `0 < x`, and `y = 1`. -/
def problem : Problem where
  nodes := #[
    ⟨.const "x" .real, []⟩, ⟨.realMul, [0, 0]⟩, ⟨.real 2, []⟩, ⟨.eq, [1, 2]⟩, ⟨.real 0, []⟩,
    ⟨.realLe, [0, 4]⟩, ⟨.not, [5]⟩, ⟨.const "y" .real, []⟩, ⟨.real 1, []⟩, ⟨.eq, [7, 8]⟩]
  asserts := #[3, 6, 9]

def model : Model := ({} : Model).set "y" (.real 1)

/-- The certificate for a root of `x * x - 2` between two numbers. -/
def certificate (lower upper : Rat) (rises : Bool := true) : Certificate where
  nodes := #[
    ⟨.real (-2), []⟩, ⟨.realAdd, [1, 10]⟩, ⟨.real lower, []⟩, ⟨.real upper, []⟩, ⟨.eq, [0, 12]⟩,
    ⟨.eq, [0, 13]⟩, ⟨.realLe, [12, 0]⟩, ⟨.realLe, [0, 13]⟩, ⟨.realLe, [11, 4]⟩, ⟨.realLe, [4, 11]⟩,
    ⟨.not, [18]⟩, ⟨.not, [19]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [3, 22]⟩, ⟨.not, [23]⟩]
  known := [9]
  steps := [{
    name := "x", var := 0, poly := 11, lower, upper, rises, zero := 4, low := 12, high := 13, atLow := 14
    atHigh := 15, above := 16, below := 17, most := 18, least := 19, notMost := 20, notLeast := 21 }]
  all := 23
  wrong := 24

def accepts (c : Certificate) (p : Problem := problem) (m : Model := model) : Bool := c.check Cover.refute p m

#guard accepts (certificate 1 2)
#guard accepts (certificate (7 / 5) (3 / 2))
-- There is no root between these.
#guard !accepts (certificate (3 / 2) 2)
#guard !accepts (certificate 1 (7 / 5))
#guard !accepts (certificate 2 1)
-- The other root is negative, and the polynomial falls there.
#guard !accepts (certificate (-2) (-1) false)
#guard !accepts (certificate 1 2 false)
def onlyEquation (c : Certificate) : Bool :=
  accepts { c with nodes := c.nodes.set! 14 ⟨.not, [3]⟩, all := 3 } { problem with asserts := #[3] }
#guard onlyEquation (certificate (-2) (-1) false)
#guard !onlyEquation (certificate (-2) (-1))
#guard onlyEquation (certificate 1 2)
-- Both roots are between these, but nothing says which one it is.
#guard !accepts (certificate (-3) 3)

/-- The first step with a change. -/
def changed (f : RootStep → RootStep) : Certificate :=
  let c := certificate 1 2
  { c with steps := c.steps.map f }

-- Each node has to be what it is for.
#guard accepts (changed id)
#guard !accepts (changed ({ · with var := 7 }))
#guard !accepts (changed ({ · with name := "y" }))
#guard !accepts (changed ({ · with poly := 1 }))
#guard !accepts (changed ({ · with zero := 8 }))
#guard !accepts (changed ({ · with lower := 0 }))
#guard !accepts (changed ({ · with upper := 3 }))
#guard !accepts (changed ({ · with most := 19, notMost := 21 }))
#guard !accepts (changed ({ · with notLeast := 20 }))
#guard !accepts (changed ({ · with atLow := 15 }))
#guard !accepts (changed ({ · with above := 17 }))
#guard !accepts (changed ({ · with below := 16 }))
-- What is known has to be true in the model, and cannot be about the root.
#guard !accepts (certificate 1 2) (m := ({} : Model).set "y" (.real 2))
#guard !accepts { certificate 1 2 with known := [9, 16] } (m := model.set "x" (.real 1))
#guard !accepts { certificate 1 2 with known := [] }
-- The last claim has to be about all assertions.
#guard !accepts { certificate 1 2 with all := 22 }
#guard !accepts { certificate 1 2 with wrong := 21 }
#guard !accepts (certificate 1 2) { problem with asserts := #[3, 6] }
#guard !accepts (certificate 1 2) { problem with asserts := #[3, 6, 9, 9] }

end EremosTests.Roots
