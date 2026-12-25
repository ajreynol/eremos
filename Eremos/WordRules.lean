import Eremos.Dom
import Eremos.Problem

/-!
# What operators on bit-vectors imply

Every operator implies something about the intervals and about the known bits of its
result and its arguments, in all directions. Neither a bit-vector nor an operator is
ever taken apart into single bits.

A rule may assume that every argument is below `2 ^ w` for its width `w`, and has to be
monotone, as `Eremos/Rules.lean` explains.
-/

namespace Eremos

/-- The facts if the condition holds, and none otherwise. -/
@[inline] def given (c : Bool) (facts : List α) : List α := if c then facts else []

namespace Dom

/-- `2 ^ w - 1 - x` for `x` in the domain. -/
def invert (w : Nat) (d : Dom) : Dom :=
  .num ((Itv.point (2 ^ w - 1 : Nat)).sub d.itv) (d.bits.flip w)

/-- `-x` modulo `2 ^ w` for `x` in the domain. -/
def negate (w : Nat) (d : Dom) : Dom :=
  .num (d.itv.neg.wrap (pow2 w : Nat)) ((d.bits.flip w).add w (.exact w 0) true)

/-- `x - y` modulo `2 ^ w`. -/
def minus (w : Nat) (x y : Dom) : Dom :=
  .num ((x.itv.sub y.itv).wrap (pow2 w : Nat)) (x.bits.add w (y.bits.flip w) true)

/-- `x / 2 ^ k`. -/
def shiftDown (k : Nat) (d : Dom) : Dom :=
  .num (d.itv.div (pow2 k : Nat)) (d.bits.shiftDown k)

/-- The numbers `x` for which `x / 2 ^ k` is in the domain. -/
def unshiftDown (k : Nat) (d : Dom) : Dom :=
  .num ((d.itv.scale (pow2 k : Nat)).add ⟨some 0, some (2 ^ k - 1 : Nat)⟩) (d.bits.shiftUp k)

/-- Forget the bits above `w`, because `reduce` takes the highest bit that is known to be
zero for the width. -/
def narrow (w : Nat) (d : Dom) : Dom := .num d.itv (d.bits.low (w + 1))

/-- `x % 2 ^ k`. -/
def lowBits (k : Nat) (d : Dom) : Dom :=
  .num (d.itv.wrap (pow2 k : Nat)) (d.bits.low k)

end Dom

/-- A number whose product with `x` is `1` modulo `2 ^ w`, if `x` is odd. Each round
doubles the number of bits that are right. -/
def inverse (w x : Nat) : Nat :=
  (List.range (w.log2 + 1)).foldl (init := x % 2 ^ w) fun v _ =>
    v * (2 ^ w + 2 - x * v % 2 ^ w) % 2 ^ w

/-- The exponent, if the number is a power of two. -/
def exponent? (n : Int) : Option Nat :=
  let k := n.toNat.log2
  if n = (pow2 k : Nat) then some k else none

/-- The quotient of all members, if there is only one, of intervals of natural numbers. -/
def quotient? : Itv → Itv → Option Int
  | ⟨some a, some b⟩, ⟨some c, some d⟩ =>
    if 0 ≤ a ∧ 1 ≤ c ∧ a / d = b / c then some (a / d) else none
  | _, _ => none

/-- What it implies that node `i` is `a * 2 ^ k` modulo `2 ^ w`. -/
def impliedShift (get : Nat → Dom) (w i a k : Nat) : List (Nat × Dom) :=
  let (r, x) := (get i, get a)
  [(i, .num ((x.itv.scale (pow2 k : Nat)).wrap (pow2 w : Nat))
      (((x.bits.shiftUp k).meet (.exact k 0)).low w)),
    (a, .num .top ((r.bits.low w).shiftDown k))]

def impliedWord (get : Nat → Dom) (i : Nat) : Op → List Nat → List (Nat × Dom)
  | .word w n, [] => [(i, .num (.point n) (.exact (w + 1) n))]
  | .wordUnary .not w, [a] => [(i, (get a).invert w), (a, (get i).invert w)]
  | .wordUnary .neg w, [a] => [(i, (get a).negate w), (a, (get i).negate w)]
  | .wordUnary .lowest w, [a] =>
    let x := get a
    let value := match x.point? with
      | some n => [(i, .num (.point (lowestFrom n.toNat 0 w)))]
      | none => []
    value ++ [(i, .num (.atMost w))] ++ given x.itv.isTrue [(i, .num (.atMost (w - 1)))]
  | .wordUnary .highest w, [a] =>
    let value := match (get a).point? with
      | some n => [(i, .num (.point n.toNat.log2))]
      | none => []
    value ++ [(i, .num (.atMost (w - 1 : Nat)))]
  | .wordBinary .and _, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    [(i, .num ⟨none, Itv.tighter min x.itv.hi y.itv.hi⟩ (x.bits.and y.bits)),
      (a, .num ⟨r.itv.lo, none⟩ (r.bits.andInv y.bits)),
      (b, .num ⟨r.itv.lo, none⟩ (r.bits.andInv x.bits))]
  | .wordBinary .or _, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    [(i, .num ⟨Itv.tighter max x.itv.lo y.itv.lo, none⟩ (x.bits.or y.bits)),
      (a, .num ⟨none, r.itv.hi⟩ (r.bits.orInv y.bits)),
      (b, .num ⟨none, r.itv.hi⟩ (r.bits.orInv x.bits))]
  | .wordBinary .xor _, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    [(i, .num .top (x.bits.xor y.bits)), (a, .num .top (r.bits.xor y.bits)),
      (b, .num .top (r.bits.xor x.bits))]
  | .wordBinary .add w, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    [(i, .num ((x.itv.add y.itv).wrap (pow2 w : Nat)) (x.bits.add w y.bits false)),
      (a, r.minus w y), (b, r.minus w x)]
  | .wordBinary .mul w, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    let product := x.itv.mul y.itv
    -- An odd factor can be undone.
    let byConstant (d : Dom) (c : Nat) := match d.point? with
      | some k =>
        if r.bits.known = 0 then [] else
        let v := inverse w k.toNat
        given (k.toNat * v % 2 ^ w == 1 % 2 ^ w) [(c, .num .top (r.bits.mul w (.exact w v)))]
      | none => []
    -- All bits are known to move by a power of two, and not only the lowest ones.
    let byPower (d : Dom) (c : Nat) := match d.itv.point?.bind exponent? with
      | some k => impliedShift get w i c k
      | none => []
    [(i, .num (product.wrap (pow2 w : Nat)) (x.bits.mul w y.bits))] ++
      byConstant x b ++ byConstant y a ++ byPower x b ++ byPower y a ++
      -- The product is that of integers if it is small enough.
      given (product.hi.any (· < ((pow2 w : Nat) : Int)))
        ((match x.itv.point? with
          | some k => given (k != 0) [(b, .num (r.itv.unscale k))]
          | none => []) ++
        (match y.itv.point? with
          | some k => given (k != 0) [(a, .num (r.itv.unscale k))]
          | none => []))
  | .wordBinary .udiv w, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    given y.itv.isTrue
      [(i, .num ⟨match x.itv.lo, y.itv.hi with
          | some l, some h => if 0 ≤ l then some (l / h) else none
          | _, _ => none,
        match x.itv.hi, y.itv.lo with
          | some h, some l => some (h / l)
          | _, _ => none⟩),
        (a, .num ⟨match r.itv.lo, y.itv.lo with
          | some l, some k => if 0 ≤ l then some (l * k) else none
          | _, _ => none,
        match r.itv.hi, y.itv.hi with
          | some h, some k => some ((h + 1) * k - 1)
          | _, _ => none⟩)] ++
      given y.itv.isFalse [(i, .num (.point (2 ^ w - 1 : Nat)))] ++
      given (r.itv.hi.any (· < ((2 ^ w - 1 : Nat) : Int))) [(b, .num (.atLeast 1))] ++
      (match y.itv.point?.bind exponent? with
        | some k => [(i, x.shiftDown k), (a, (r.unshiftDown k).narrow w)]
        | none => [])
  | .wordBinary .urem _, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    [(i, .num ⟨none, x.itv.hi⟩), (a, .num ⟨r.itv.lo, none⟩)] ++
      given y.itv.isTrue [(i, .num ⟨none, y.itv.hi.map (· - 1)⟩),
        (b, .num ⟨r.itv.lo.map (· + 1), none⟩)] ++
      given (y.itv.isFalse || (y.itv.sub x.itv).isTrue) [(i, x), (a, r)] ++
      (match y.itv.point?.bind exponent? with
        | some k => [(i, x.lowBits k), (a, .num .top (r.bits.low k))]
        | none => []) ++
      (match quotient? x.itv y.itv with
        | some q => [(i, .num (x.itv.sub (y.itv.scale q))), (a, .num (r.itv.add (y.itv.scale q)))] ++
          given (q != 0) [(b, .num ((x.itv.sub r.itv).unscale q))]
        | none => [])
  | .wordBinary .shl w, [a, b] =>
    let (r, y) := (get i, get b)
    given r.itv.isTrue [(b, .num (.atMost (w - 1)))] ++
      match y.itv.point? with
      | some k => if k < w then impliedShift get w i a k.toNat else [(i, .num (.point 0))]
      | none => []
  | .wordBinary .lshr w, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    given r.itv.isTrue [(b, .num (.atMost (w - 1)))] ++
      [(i, .num ⟨none, x.itv.hi⟩), (a, .num ⟨r.itv.lo, none⟩)] ++
      match y.itv.point? with
      | some k =>
        if k < w then [(i, x.shiftDown k.toNat), (a, (r.unshiftDown k.toNat).narrow w)]
        else [(i, .num (.point 0))]
      | none => []
  | .concat w, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    [(i, .num ((x.itv.scale (pow2 w : Nat)).add y.itv) ((x.bits.shiftUp w).meet (y.bits.low w))),
      (a, r.shiftDown w), (b, r.lowBits w)]
  | .extract h l, [a] =>
    let (r, x) := (get i, get a)
    let k := h + 1 - l
    [(i, (x.shiftDown l).lowBits k), (a, .num .top ((r.bits.low k).shiftUp l))] ++
      given (x.itv.hi.any (· < ((2 ^ (h + 1) : Nat) : Int))) [(a, r.unshiftDown l)]
  | .zeroExtend _, [a] =>
    let (r, x) := (get i, get a)
    [(i, x), (a, .num r.itv (r.bits.low (x.bits.zeros.log2 + 1)))]
  | .signExtend w k, [a] =>
    let (r, x) := (get i, get a)
    -- These bits of the result are all equal to the highest one of the argument.
    let high := Bits.diff (Bits.mask (k + w)) (Bits.mask (w - 1))
    let shift : Int := (2 ^ (k + w) - 2 ^ w : Nat)
    [(i, .num .top (x.bits.low (w - 1))), (a, .num .top (r.bits.low (w - 1)))] ++
      given (x.bits.ones.testBit (w - 1) || r.bits.ones &&& high != 0)
        [(i, .num (x.itv.add (.point shift)) ⟨high, 0⟩),
          (a, .num (r.itv.sub (.point shift)) ⟨2 ^ (w - 1), 0⟩)] ++
      given (x.bits.zeros.testBit (w - 1) || r.bits.zeros &&& high != 0)
        [(i, .num x.itv ⟨0, high⟩), (a, .num r.itv ⟨0, 2 ^ (w - 1)⟩)]
  | .intToWord w, [a] => [(i, .num ((get a).itv.wrap (pow2 w : Nat)))]
  | _, _ => []

end Eremos
