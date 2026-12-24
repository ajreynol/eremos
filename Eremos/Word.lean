/-!
# Operators on bit-vectors

A bit-vector of width `w` stands for a number below `2 ^ w`. Each operator is a function
on these numbers, and the result is reduced modulo `2 ^ w` by whoever uses it.

`verification/EremosProofs/Word.lean` proves that these are the operators of Logos.
-/

namespace Eremos

/-- Operators on one bit-vector that keep its width. -/
inductive WordUnary where
  | not
  | neg
  /-- The position of the lowest bit that is one, or the width if there is none. No script has
  this operator, but the search uses it. -/
  | lowest
  /-- The same for the highest bit that is one, or `0` if there is none. -/
  | highest
deriving DecidableEq, Repr, Hashable, Inhabited

/-- Operators on two bit-vectors of one width that keep it. -/
inductive WordBinary where
  | and
  | or
  | xor
  | add
  | mul
  | udiv
  | urem
  | shl
  | lshr
deriving DecidableEq, Repr, Hashable, Inhabited

/-- The position of the lowest bit from `k` on that is one, among the next `n`, or else `k + n`. -/
def lowestFrom (x k : Nat) : Nat → Nat
  | 0 => k
  | n + 1 => if x.testBit k then k else lowestFrom x (k + 1) n

def WordUnary.apply (w x : Nat) : WordUnary → Nat
  | .not => 2 ^ w - 1 - x
  | .neg => 2 ^ w - x
  | .lowest => lowestFrom x 0 w
  | .highest => x.log2

/-- Division by zero gives the greatest number, and the remainder is then `x`. -/
def WordBinary.apply (w x y : Nat) : WordBinary → Nat
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .add => x + y
  | .mul => x * y
  | .udiv => if y = 0 then 2 ^ w - 1 else x / y
  | .urem => x % y
  -- The shift can be a huge number, whose power of two must not be computed.
  | .shl => if y < w then x * 2 ^ y else 0
  | .lshr => if y < w then x / 2 ^ y else 0

/-- Repeat the highest of `w` bits in `k` new ones above it. -/
def signExtend (w k x : Nat) : Nat :=
  if x < 2 ^ (w - 1) then x else x + (2 ^ (k + w) - 2 ^ w)

end Eremos
