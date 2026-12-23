/-!
# Known bits

What is known of the bits of a natural number: some are one, and some are zero.
`verification/EremosProofs/Bits.lean` proves that each operation says only what is true
of the result.
-/

namespace Eremos

structure Bits where
  /-- The bits that are one. -/
  ones : Nat := 0
  /-- The bits that are zero. -/
  zeros : Nat := 0
deriving DecidableEq, Repr, Inhabited, Hashable

namespace Bits

/-- The bits of `x` that are not in `y`. -/
def diff (x y : Nat) : Nat := x ^^^ (x &&& y)

/-- The number whose lowest `w` bits are ones. -/
def mask (w : Nat) : Nat := 2 ^ w - 1

/-- Everything about the lowest `w` bits of `n`. -/
def exact (w n : Nat) : Bits := ⟨n % 2 ^ w, diff (mask w) n⟩

def meet (a b : Bits) : Bits := ⟨a.ones ||| b.ones, a.zeros ||| b.zeros⟩

def join (a b : Bits) : Bits := ⟨a.ones &&& b.ones, a.zeros &&& b.zeros⟩

/-- Some bit has to be both one and zero. -/
def isEmpty (a : Bits) : Bool := a.ones &&& a.zeros != 0

/-- The lowest `w` bits, and nothing about the others. -/
def low (w : Nat) (a : Bits) : Bits := ⟨a.ones % 2 ^ w, a.zeros % 2 ^ w⟩

/-- The lowest `w` bits, each replaced by the other. -/
def flip (w : Nat) (a : Bits) : Bits := ⟨a.zeros % 2 ^ w, a.ones % 2 ^ w⟩

def and (a b : Bits) : Bits := ⟨a.ones &&& b.ones, a.zeros ||| b.zeros⟩
def or (a b : Bits) : Bits := ⟨a.ones ||| b.ones, a.zeros &&& b.zeros⟩
def xor (a b : Bits) : Bits :=
  ⟨(a.ones &&& b.zeros) ||| (a.zeros &&& b.ones), (a.ones &&& b.ones) ||| (a.zeros &&& b.zeros)⟩

/-- What `x` must be if `x &&& y` has the bits `r`. -/
def andInv (r y : Bits) : Bits := ⟨r.ones, r.zeros &&& y.ones⟩
/-- What `x` must be if `x ||| y` has the bits `r`. -/
def orInv (r y : Bits) : Bits := ⟨r.ones &&& y.zeros, r.zeros⟩

/-- Divide by `2 ^ k`. -/
def shiftDown (k : Nat) (a : Bits) : Bits := ⟨a.ones >>> k, a.zeros >>> k⟩
/-- Multiply by `2 ^ k`, and add something smaller. -/
def shiftUp (k : Nat) (a : Bits) : Bits := ⟨a.ones <<< k, a.zeros <<< k⟩

/-- The bits of `(x + y + c) % 2 ^ w` for a carry `c`. The carry into each bit is the sum
without the two bits that were added to it. It only grows with `x` and `y`, so it is
known where the least and the greatest `x` and `y` have the same. -/
def add (w : Nat) (a b : Bits) (carry : Bool) : Bits :=
  let c := carry.toNat
  let (x, y) := (a.ones % 2 ^ w, b.ones % 2 ^ w)
  let (x', y') := (diff (mask w) a.zeros, diff (mask w) b.zeros)
  let least := (x + y + c) ^^^ x ^^^ y
  let greatest := (x' + y' + c) ^^^ x' ^^^ y'
  ((a.xor b).xor ⟨least, diff (mask w) greatest⟩).low w

/-- The greatest number below `2 ^ w` with these bits. The least one is `ones`. -/
def greatest (w : Nat) (a : Bits) : Nat := diff (mask w) a.zeros

/-- The bits of a number below `2 ^ w` that is from `lo` to `hi`. If the highest unknown
bit can be only one or only zero in there, it is known, and then the next one may be. If
it can be both, then so can all others. -/
def between (w lo hi : Nat) : Nat → Bits → Bits
  | 0, a => a
  | n + 1, a =>
    let unknown := diff (mask w) (a.ones ||| a.zeros)
    if unknown = 0 then a
    else
      let bit := 2 ^ unknown.log2
      let (one, zero) := (a.meet ⟨bit, 0⟩, a.meet ⟨0, bit⟩)
      if hi < one.ones then between w lo hi n zero
      else if zero.greatest w < lo then between w lo hi n one
      else a

/-- The least number from `lo` on that has these bits, below `2 ^ w`, if there is one. -/
def leastFrom (w lo : Nat) (a : Bits) : Option Nat := Id.run do
  if lo ≤ a.ones then return some a.ones
  -- The least number that agrees with `lo` above some bit and is greater there.
  let mut above : Option Nat := none
  for j in [0:w] do
    let k := w - 1 - j
    let bit := 2 ^ k
    let next := (lo >>> (k + 1)) <<< (k + 1) ||| bit ||| a.ones % bit
    if lo.testBit k then
      if a.zeros.testBit k then return above
    else if a.ones.testBit k then return some next
    else if !a.zeros.testBit k then above := some next
  return some lo

/-- The single bits of a number. -/
def split (x : Nat) : List Nat :=
  if x = 0 then [] else (List.range (x.log2 + 1)).filterMap fun k => if x.testBit k then some (2 ^ k) else none

/-- The position of the lowest one. -/
def lowestOne (x : Nat) : Nat := (diff x (x - 1)).log2

/-- A number of lowest bits that are all known. -/
def known (a : Bits) : Nat :=
  let bits := a.ones ||| a.zeros
  let k := lowestOne (bits + 1)
  if bits % 2 ^ k = mask k then k else 0

/-- A number of lowest bits, at most `k`, that are zero in `x`. -/
def trailing (k x : Nat) : Nat :=
  let t := if x = 0 then k else min k (lowestOne x)
  if x % 2 ^ t = 0 then t else 0

/-- The lowest bits of `x * y % 2 ^ w`. Zeros at the end of one factor make more bits of
the other count. -/
def mul (w : Nat) (a b : Bits) : Bits :=
  let (i, j) := (a.known, b.known)
  let (x, y) := (a.ones % 2 ^ i, b.ones % 2 ^ j)
  exact (min w (min (i + trailing j y) (j + trailing i x))) (x * y)

end Bits

end Eremos
