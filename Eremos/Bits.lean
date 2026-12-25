/-!
# Known bits

What is known of the bits of a natural number: some are one, and some are zero.
`verification/EremosProofs/Bits.lean` proves that each operation says only what is true
of the result.
-/

namespace Eremos

/-- `2 ^ w`. The definition is what proofs see, and compiled programs run `powerOfTwo`. -/
@[reducible, noinline] def pow2 (w : Nat) : Nat := 2 ^ w

/-- The powers that programs need most often. Lean computes powers with large numbers. -/
def powersOfTwo : Array Nat := Array.ofFn (n := 129) fun i => 2 ^ i.val

/-- The same as `pow2`, but from a table. -/
def powerOfTwo (w : Nat) : Nat := if h : w < powersOfTwo.size then powersOfTwo[w] else 2 ^ w

/-- This lets the compiler use the table. -/
@[csimp] theorem pow2_eq_powerOfTwo : @pow2 = @powerOfTwo := by
  funext w
  unfold powerOfTwo powersOfTwo
  split <;> simp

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
def mask (w : Nat) : Nat := pow2 w - 1

/-- Everything about the lowest `w` bits of `n`. -/
def exact (w n : Nat) : Bits := ⟨n % pow2 w, diff (mask w) n⟩

def meet (a b : Bits) : Bits := ⟨a.ones ||| b.ones, a.zeros ||| b.zeros⟩

def join (a b : Bits) : Bits := ⟨a.ones &&& b.ones, a.zeros &&& b.zeros⟩

/-- Some bit has to be both one and zero. -/
def isEmpty (a : Bits) : Bool := a.ones &&& a.zeros != 0

/-- The lowest `w` bits, and nothing about the others. -/
def low (w : Nat) (a : Bits) : Bits := ⟨a.ones % pow2 w, a.zeros % pow2 w⟩

/-- The lowest `w` bits, each replaced by the other. -/
def flip (w : Nat) (a : Bits) : Bits := ⟨a.zeros % pow2 w, a.ones % pow2 w⟩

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
  let (x, y) := (a.ones % pow2 w, b.ones % pow2 w)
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
      let bit := pow2 unknown.log2
      let (one, zero) := (a.meet ⟨bit, 0⟩, a.meet ⟨0, bit⟩)
      if hi < one.ones then between w lo hi n zero
      else if zero.greatest w < lo then between w lo hi n one
      else a

/-- The position of the lowest one. -/
def lowestOne (x : Nat) : Nat := (diff x (x - 1)).log2

/-- The least number from `lo` on that has these bits, below `2 ^ w`, if there is one. -/
def leastFrom (w lo : Nat) (a : Bits) : Option Nat :=
  if lo ≤ a.ones then some a.ones
  else if pow2 w ≤ lo then none
  else
    let wrong := (lo &&& a.zeros) ||| diff a.ones lo
    if wrong = 0 then some lo
    else
      -- It agrees with `lo` above some bit and is greater there. That is the highest wrong bit if it has to
      -- be one, and else the lowest one above it that can be.
      let k := wrong.log2
      let above (k : Nat) : Nat := ((lo >>> k) ||| 1) * pow2 k ||| a.ones % pow2 k
      if a.ones.testBit k then some (above k)
      else
        let free := diff (mask w) (lo ||| a.zeros) >>> (k + 1)
        if free = 0 then none else some (above (k + 1 + lowestOne free))

/-- The single bits of a number. -/
def split (x : Nat) : List Nat :=
  if x = 0 then [] else (List.range (x.log2 + 1)).filterMap fun k => if x.testBit k then some (pow2 k) else none

/-- A number of lowest bits that are all known. -/
def known (a : Bits) : Nat :=
  let bits := a.ones ||| a.zeros
  let k := lowestOne (bits + 1)
  if bits % pow2 k = mask k then k else 0

/-- A number of lowest bits, at most `k`, that are zero in `x`. -/
def trailing (k x : Nat) : Nat :=
  let t := if x = 0 then k else min k (lowestOne x)
  if x % pow2 t = 0 then t else 0

/-- The lowest bits of `x * y % 2 ^ w`. Zeros at the end of one factor make more bits of
the other count. -/
def mul (w : Nat) (a b : Bits) : Bits :=
  let (i, j) := (a.known, b.known)
  let (x, y) := (a.ones % pow2 i, b.ones % pow2 j)
  exact (min w (min (i + trailing j y) (j + trailing i x))) (x * y)

end Bits

end Eremos
