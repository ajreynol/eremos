import Eremos.Bits

/-! Tests for functions on bits that only the search uses, so that nothing is proven about them. -/

namespace Eremos.BitsTests

/-- The least number from `lo` on that has these bits, found by trying all. -/
def leastOf (w lo : Nat) (a : Bits) : Option Nat :=
  (List.range (2 ^ w)).find? fun n => lo ≤ n && n &&& a.ones == a.ones && n &&& a.zeros == 0

#guard (List.range 5).all fun w => (List.range (2 ^ w + 1)).all fun lo =>
  (List.range (2 ^ w)).all fun ones => (List.range (2 ^ w)).all fun zeros =>
    ones &&& zeros != 0 || Bits.leastFrom w lo ⟨ones, zeros⟩ == leastOf w lo ⟨ones, zeros⟩

-- The table ends at 128.
#guard (List.range 140).all fun w => pow2 w == 2 ^ w && powerOfTwo w == 2 ^ w

end Eremos.BitsTests
