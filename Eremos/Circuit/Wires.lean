import Eremos.Problem
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit

/-!
# Problems as circuits

A term about Booleans and bit-vectors becomes a circuit of `and` gates and inverters, with one wire
for each bit of its value. The circuits for sums, products and so on are those of Lean's own library
`Std`, which also proves what they compute. What is said here about the wires of a problem is proven
in `verification/EremosProofs/Circuit/Wires.lean`.

A term that this does not know gives an input for each of its bits, so a circuit says less than the
problem, but nothing wrong.

Circuits are large, so there must be only one reference to them when they grow. This is why
functions here return what they were given even if they have nothing to add.
-/

namespace Eremos.Circuit

open Std.Sat Std.Tactic.BVDecide Std.Tactic.BVDecide.BVExpr.bitblast

/-- Its inputs are bits of the values of nodes. A Boolean has one bit. -/
abbrev Gates := AIG BVBit

/-- The wires for the value of a node. -/
inductive Wires (g : Gates) where
  | bool (r : AIG.Ref g)
  /-- The lowest bit comes first. -/
  | word (width : Nat) (bits : AIG.RefVec g width)
  /-- An integer in two's complement. -/
  | number (width : Nat) (bits : AIG.RefVec g width)

theorem isPrefix_trans {a b c : Array (AIG.Decl BVBit)} (h : AIG.IsPrefix a b)
    (h' : AIG.IsPrefix b c) : AIG.IsPrefix a c :=
  .of (Nat.le_trans h.size_le h'.size_le) fun i hi =>
    (h'.idx_eq i (Nat.lt_of_lt_of_le hi h.size_le)).trans (h.idx_eq i hi)

/-- A circuit with more gates, and maybe wires in it. -/
structure Extension (g : Gates) where
  gates : Gates
  extends_ : AIG.IsPrefix g.decls gates.decls
  wires : Option (Wires gates)

namespace Extension

variable {g : Gates}

/-- Wires that are there already. -/
def here (w : Wires g) : Extension g := ⟨g, .rfl, some w⟩

/-- Nothing new. -/
def nothing : Extension g := ⟨g, .rfl, none⟩

@[inline] def ofBit (e : AIG.Entrypoint BVBit) (h : AIG.IsPrefix g.decls e.aig.decls) : Extension g :=
  ⟨e.aig, h, some (.bool e.ref)⟩

@[inline] def ofWord {w : Nat} (e : AIG.RefVecEntry BVBit w)
    (h : AIG.IsPrefix g.decls e.aig.decls) : Extension g :=
  ⟨e.aig, h, some (.word w e.vec)⟩

@[inline] def ofNumber {w : Nat} (e : AIG.RefVecEntry BVBit w)
    (h : AIG.IsPrefix g.decls e.aig.decls) : Extension g :=
  ⟨e.aig, h, some (.number w e.vec)⟩

end Extension

/-- A word made of any wires. -/
def pick {g : Gates} (w : Nat) (bit : Nat → AIG.Ref g) : AIG.RefVec g w where
  refs := .ofFn fun i => .mk (bit i).gate (bit i).invert
  hrefs := by intro i hi; simpa using (bit i).hgate

/-- Bit `i` of a word, or a zero above it. -/
@[inline] def bitOr {g : Gates} {w : Nat} (v : AIG.RefVec g w) (i : Nat) (above : AIG.Ref g) :
    AIG.Ref g :=
  if h : i < w then v.get i h else above

/-- The same integer in two's complement with `w` bits, which are at least as many. -/
def widen {g : Gates} {u : Nat} (v : AIG.RefVec g u) (w : Nat) : AIG.RefVec g w :=
  pick w fun i => bitOr v i (bitOr v (u - 1) (g.mkConstCached false))

section

variable (g : Gates) {w : Nat} (a b : AIG.RefVec g w)

/-- Whether two words are equal. -/
def equalWords : Extension g :=
  .ofBit (BVPred.mkEq g ⟨a, b⟩) (AIG.LawfulOperator.isPrefix_aig (f := BVPred.mkEq) ..)

/-- The quotient, which is the greatest number if the divisor is zero. -/
def quotientWord : Extension g :=
  match h : blastUdiv g ⟨a, b⟩ with
  | ⟨g₁, q⟩ =>
    have h₁ : AIG.IsPrefix g.decls g₁.decls := by
      have := AIG.LawfulVecOperator.isPrefix_aig (f := blastUdiv) g ⟨a, b⟩
      rwa [h] at this
    match h' : BVPred.mkEq g₁ ⟨b.cast h₁.size_le, blastConst g₁ 0⟩ with
    | ⟨g₂, z⟩ =>
      have h₂ : AIG.IsPrefix g₁.decls g₂.decls := by
        have := AIG.LawfulOperator.isPrefix_aig (f := BVPred.mkEq) g₁
          ⟨b.cast h₁.size_le, blastConst g₁ 0⟩
        rwa [h'] at this
      .ofWord (AIG.RefVec.ite g₂ ⟨z, blastConst g₂ (.allOnes w), q.cast h₂.size_le⟩)
        (isPrefix_trans (isPrefix_trans h₁ h₂)
          (AIG.LawfulVecOperator.isPrefix_aig (f := AIG.RefVec.ite) ..))

/-- Whether two wires are the same. -/
@[inline] def same {g : Gates} (r s : AIG.Ref g) : Bool := r.gate == s.gate && r.invert == s.invert

/-- The first word if `c` is true, and otherwise the second one. There are no gates for bits that both have. -/
def chooseWord (c : AIG.Ref g) : Extension g :=
  let zero := g.mkConstCached false
  let other (v : AIG.RefVec g w) : AIG.RefVec g w :=
    pick w fun i => if same (bitOr a i zero) (bitOr b i zero) then zero else bitOr v i zero
  match h : AIG.RefVec.ite g ⟨c, other a, other b⟩ with
  | ⟨g₁, r⟩ =>
    have h₁ : AIG.IsPrefix g.decls g₁.decls := by
      have := AIG.LawfulVecOperator.isPrefix_aig (f := AIG.RefVec.ite) g ⟨c, other a, other b⟩
      rwa [h] at this
    ⟨g₁, h₁, some (.word w (pick w fun i =>
      if same (bitOr a i zero) (bitOr b i zero) then (bitOr a i zero).cast h₁.size_le
      else bitOr r i (g₁.mkConstCached false)))⟩

/-- A circuit with more gates, and a word in it. -/
structure Longer (g : Gates) (w : Nat) where
  gates : Gates
  extends_ : AIG.IsPrefix g.decls gates.decls
  bits : AIG.RefVec gates w

/-- The word with the opposite sign if `s` is true. If the highest bits of the word are all `s`, then those of the
result are zero, without any gates. -/
def negateIf (s : AIG.Ref g) : Longer g w :=
  match h : AIG.RefVec.zip g ⟨a, pick w fun _ => s⟩ AIG.mkXorCached with
  | ⟨g₁, x⟩ =>
    have h₁ : AIG.IsPrefix g.decls g₁.decls := by
      have : AIG.IsPrefix g.decls (AIG.RefVec.zip g ⟨a, pick w fun _ => s⟩ AIG.mkXorCached).aig.decls :=
        .of (AIG.RefVec.zip_le_size ..) fun _ _ => AIG.RefVec.zip_decl_eq _ _ _ _ _
      rwa [h] at this
    let one : AIG.RefVec g₁ w :=
      pick w fun i => if i = 0 then s.cast h₁.size_le else g₁.mkConstCached false
    match h' : blastAdd g₁ ⟨x, one⟩ with
    | ⟨g₂, r⟩ => ⟨g₂, isPrefix_trans h₁ (by
        have := AIG.LawfulVecOperator.isPrefix_aig (f := blastAdd) g₁ ⟨x, one⟩
        rwa [h'] at this), r⟩

/-- The product of two words. If the bits `s` and `t` are true, then the words with the opposite signs are
multiplied, which gives the same with the right sign. -/
def signedProduct (s t : AIG.Ref g) : Longer g w :=
  match negateIf g a s with
  | ⟨g₁, h₁, x⟩ => match negateIf g₁ (b.cast h₁.size_le) (t.cast h₁.size_le) with
    | ⟨g₂, h₂, y⟩ =>
      have h₁₂ := isPrefix_trans h₁ h₂
      match h : blastMul g₂ ⟨x.cast h₂.size_le, y⟩ with
      | ⟨g₃, z⟩ =>
        have h₃ : AIG.IsPrefix g₂.decls g₃.decls := by
          have := AIG.LawfulVecOperator.isPrefix_aig (f := blastMul) g₂ ⟨x.cast h₂.size_le, y⟩
          rwa [h] at this
        have h₁₃ := isPrefix_trans h₁₂ h₃
        match h' : g₃.mkXorCached ⟨s.cast h₁₃.size_le, t.cast h₁₃.size_le⟩ with
        | ⟨g₄, u⟩ =>
          have h₄ : AIG.IsPrefix g₃.decls g₄.decls := by
            have := AIG.LawfulOperator.isPrefix_aig (f := AIG.mkXorCached) g₃
              ⟨s.cast h₁₃.size_le, t.cast h₁₃.size_le⟩
            rwa [h'] at this
          match negateIf g₄ (z.cast h₄.size_le) u with
          | ⟨g₅, h₅, r⟩ => ⟨g₅, isPrefix_trans (isPrefix_trans h₁₃ h₄) h₅, r⟩

/-- The number that wires stand for, if they are constant. The gate `0` is always false. -/
def constant? {g : Gates} {w : Nat} (v : AIG.RefVec g w) : Option Nat :=
  if v.refs.all (·.gate == 0) then
    some (v.refs.toArray.foldr (init := 0) fun r n => 2 * n + r.invert.toNat)
  else none

/-- A shift by `n` to the left. -/
def shiftLeft {g : Gates} {w : Nat} (v : AIG.RefVec g w) (n : Nat) : AIG.RefVec g w :=
  pick w fun i => if i < n then g.mkConstCached false else bitOr v (i - n) (g.mkConstCached false)

/-- A shift by `n` to the right. -/
def shiftRight {g : Gates} {w : Nat} (v : AIG.RefVec g w) (n : Nat) : AIG.RefVec g w :=
  pick w fun i => bitOr v (n + i) (g.mkConstCached false)

/-- A gate for each pair of bits. -/
def bitwise (f : (g : Gates) → AIG.BinaryInput g → AIG.Entrypoint BVBit)
    [AIG.LawfulOperator BVBit AIG.BinaryInput f] [AIG.RefVec.LawfulZipOperator BVBit f] :
    Extension g :=
  .ofWord (AIG.RefVec.zip g ⟨a, b⟩ f)
    (.of (AIG.RefVec.zip_le_size ..) fun _ _ => AIG.RefVec.zip_decl_eq _ _ _ _ _)

/-- Whether all bits from the one before `n` on are the same wire. -/
def repeats {g : Gates} {w : Nat} (v : AIG.RefVec g w) (n : Nat) : Bool :=
  let zero := g.mkConstCached false
  (List.range w).all fun i => i < n || same (bitOr v i zero) (bitOr v (n - 1) zero)

/-- The fewest bits of a word, from the lowest one on, after which its highest one repeats. At least one. -/
def signedWidth {g : Gates} {w : Nat} (v : AIG.RefVec g w) : Nat :=
  let zero := g.mkConstCached false
  let top := bitOr v (w - 1) zero
  go top zero (w - 1)
where
  go (top zero : AIG.Ref g) : Nat → Nat
    | 0 => 1
    | i + 1 => if same (bitOr v i zero) top then go top zero i else i + 2

/-- The product of two words. If both have few bits below their signs, then it has few bits too. -/
def productWord : Extension g :=
  let zero := g.mkConstCached false
  let (n, m) := (signedWidth a, signedWidth b)
  let (s, t) := (bitOr a (n - 1) zero, bitOr b (m - 1) zero)
  if n + m < w && 0 < n && 0 < m && repeats a n && repeats b m then
    let low (v : AIG.RefVec g w) (n : Nat) : AIG.RefVec g n := pick n fun i => bitOr v i zero
    let u := max n 1 + max m 1
    match signedProduct g (widen (low a n) u) (widen (low b m) u) s t with
    | ⟨g₁, h, r⟩ => ⟨g₁, h, some (.word w (widen r w))⟩
  -- With a sign that several bits share, one factor gets fewer bits.
  else if min n m + 1 < w then
    let s := if n ≤ m then s else t
    match signedProduct g a b s s with
    | ⟨g₁, h, r⟩ => ⟨g₁, h, some (.word w r)⟩
  else .ofWord (blastMul g ⟨a, b⟩) (AIG.LawfulVecOperator.isPrefix_aig (f := blastMul) ..)

/-- The circuit for an operator on two words. -/
def wordBinary : WordBinary → Extension g
  | .and => bitwise g a b AIG.mkAndCached
  | .or => bitwise g a b AIG.mkOrCached
  | .xor => bitwise g a b AIG.mkXorCached
  | .add => .ofWord (blastAdd g ⟨a, b⟩) (AIG.LawfulVecOperator.isPrefix_aig (f := blastAdd) ..)
  | .mul => productWord g a b
  | .udiv => quotientWord g a b
  | .urem => .ofWord (blastUmod g ⟨a, b⟩) (AIG.LawfulVecOperator.isPrefix_aig (f := blastUmod) ..)
  | .shl => match constant? b with
    | some n => .here (.word w (shiftLeft a n))
    | none => .ofWord (blastShiftLeft g ⟨w, a, b⟩)
      (AIG.LawfulVecOperator.isPrefix_aig (f := blastShiftLeft) ..)
  | .lshr => match constant? b with
    | some n => .here (.word w (shiftRight a n))
    | none => .ofWord (blastShiftRight g ⟨w, a, b⟩)
      (AIG.LawfulVecOperator.isPrefix_aig (f := blastShiftRight) ..)

end

/-! ## Integers

An integer that has few possible values is a word in two's complement. Its width is not a part of its
sort, so an operator makes its arguments equally wide first. -/

/-- The word with the other sign, so that the order of integers is the one of words. -/
def flipSign {g : Gates} {w : Nat} (v : AIG.RefVec g w) : AIG.RefVec g w :=
  pick w fun i =>
    let r := bitOr v i (g.mkConstCached false)
    if i + 1 = w then r.not else r

/-- Wider integers than this are not made into circuits. -/
def maxWidth : Nat := 128

/-- How many bits an integer needs, or one more. -/
def widthOf (k : Int) : Nat := (if k < 0 then -k else k).toNat.log2 + 2

/-- Whether the first integer is at most the second one. -/
def isAtMost (g : Gates) {w : Nat} (a b : AIG.RefVec g w) : Extension g :=
  match h : BVPred.mkUlt g ⟨flipSign b, flipSign a⟩ with
  | ⟨g₁, r⟩ => ⟨g₁, by
      have := AIG.LawfulOperator.isPrefix_aig (f := BVPred.mkUlt) g ⟨flipSign b, flipSign a⟩
      rwa [h] at this, some (.bool r.not)⟩

/-- An input for each bit of the value of a node. -/
def inputs (g : Gates) (i : Nat) : Option Srt → Extension g
  | some .bool => .ofBit (g.mkAtomCached ⟨i, (0 : Fin 1)⟩)
      (AIG.LawfulOperator.isPrefix_aig (β := fun _ => BVBit) (f := AIG.mkAtomCached) ..)
  | some (.word w) => .ofWord (blastVar (w := w) g ⟨i⟩)
      (AIG.LawfulVecOperator.isPrefix_aig (β := fun _ w => BVVar w) (f := blastVar) ..)
  | _ => .nothing

/-- The circuit for the node `i` with an operator, given the wires for its arguments. The node gets
inputs if this does not know what the operator does. -/
def circuit (g : Gates) (i : Nat) (sort : Option Srt) : Op → List (Wires g) → Extension g
  | .bool b, [] => .here (.bool (g.mkConstCached b))
  | .not, [.bool r] => .here (.bool r.not)
  | .and, [.bool r, .bool s] =>
    .ofBit (g.mkAndCached ⟨r, s⟩) (AIG.LawfulOperator.isPrefix_aig (f := AIG.mkAndCached) ..)
  | .or, [.bool r, .bool s] =>
    .ofBit (g.mkOrCached ⟨r, s⟩) (AIG.LawfulOperator.isPrefix_aig (f := AIG.mkOrCached) ..)
  | .eq, [.bool r, .bool s] =>
    .ofBit (g.mkBEqCached ⟨r, s⟩) (AIG.LawfulOperator.isPrefix_aig (f := AIG.mkBEqCached) ..)
  | .eq, [.word u a, .word v b] => if h : v = u then equalWords g a (h ▸ b) else inputs g i sort
  | .ite, [.bool c, .bool r, .bool s] =>
    .ofBit (g.mkIfCached ⟨c, r, s⟩) (AIG.LawfulOperator.isPrefix_aig (f := AIG.mkIfCached) ..)
  | .ite, [.bool c, .word u a, .word v b] =>
    if h : v = u then chooseWord g a (h ▸ b) c else inputs g i sort
  | .word w n, [] => .here (.word w (blastConst g (.ofNat w n)))
  | .wordUnary .not _, [.word _ a] =>
    .ofWord (blastNot g a) (AIG.LawfulVecOperator.isPrefix_aig (f := blastNot) ..)
  | .wordUnary .neg _, [.word _ a] =>
    .ofWord (blastNeg g a) (AIG.LawfulVecOperator.isPrefix_aig (f := blastNeg) ..)
  | .wordBinary f _, [.word u a, .word v b] =>
    if h : v = u then wordBinary g a (h ▸ b) f else inputs g i sort
  | .wordLt, [.word u a, .word v b] =>
    if h : v = u then
      .ofBit (BVPred.mkUlt g ⟨a, h ▸ b⟩)
        (AIG.LawfulOperator.isPrefix_aig (f := BVPred.mkUlt) ..)
    else inputs g i sort
  | .concat _, [.word u a, .word v b] =>
    .here (.word (u + v) (pick _ fun i => bitOr b i (bitOr a (i - v) (g.mkConstCached false))))
  | .extract h l, [.word _ a] =>
    .here (.word (h + 1 - l) (pick _ fun i => bitOr a (l + i) (g.mkConstCached false)))
  | .zeroExtend k, [.word w a] =>
    .here (.word (k + w) (pick _ fun i => bitOr a i (g.mkConstCached false)))
  | .signExtend _ k, [.word w a] =>
    .here (.word (k + w) (pick _ fun i => bitOr a i (bitOr a (w - 1) (g.mkConstCached false))))
  | .int k, [] =>
    let w := widthOf k
    if 0 < w ∧ -2 ^ (w - 1) ≤ k ∧ k < 2 ^ (w - 1) then .here (.number w (blastConst g (.ofInt w k)))
    else inputs g i sort
  | .ite, [.bool c, .number u a, .number v b] =>
    let w := max u v
    .ofNumber (AIG.RefVec.ite g ⟨c, widen a w, widen b w⟩)
      (AIG.LawfulVecOperator.isPrefix_aig (f := AIG.RefVec.ite) ..)
  | .eq, [.number u a, .number v b] => equalWords g (widen a (max u v)) (widen b (max u v))
  | .le, [.number u a, .number v b] =>
    let w := max (max u v) 1
    isAtMost g (widen a w) (widen b w)
  | .add, [.number u a, .number v b] =>
    let w := max (max u v) 1 + 1
    .ofNumber (blastAdd g ⟨widen a w, widen b w⟩) (AIG.LawfulVecOperator.isPrefix_aig (f := blastAdd) ..)
  | .mul, [.number u a, .number v b] =>
    let w := max u 1 + max v 1
    .ofNumber (blastMul g ⟨widen a w, widen b w⟩) (AIG.LawfulVecOperator.isPrefix_aig (f := blastMul) ..)
  | _, _ => inputs g i sort

/-! ## The nodes of a problem -/

/-- Wires, but in no circuit in particular. -/
inductive Bundle where
  | bool (r : AIG.Fanin)
  | word (width : Nat) (bits : Vector AIG.Fanin width)
  | number (width : Nat) (bits : Vector AIG.Fanin width)

namespace Bundle

/-- Whether a circuit with `n` gates has the wires. -/
def Fits (n : Nat) : Bundle → Prop
  | bool r => r.gate < n
  | word w v | number w v => ∀ i, (h : i < w) → v[i].gate < n

theorem Fits.mono {m n : Nat} (h : m ≤ n) : {b : Bundle} → b.Fits m → b.Fits n
  | bool _, hb => Nat.lt_of_lt_of_le hb h
  | word _ _, hb | number _ _, hb => fun i hi => Nat.lt_of_lt_of_le (hb i hi) h

def ofWires {g : Gates} : Wires g → Bundle
  | .bool r => .bool (.mk r.gate r.invert)
  | .word w v => .word w v.refs
  | .number w v => .number w v.refs

theorem fits_ofWires {g : Gates} : (w : Wires g) → (ofWires w).Fits g.decls.size
  | .bool r => by simpa [ofWires, Fits] using r.hgate
  | .word _ v | .number _ v => fun _ hi => v.hrefs hi

def wires (g : Gates) : (b : Bundle) → b.Fits g.decls.size → Wires g
  | bool r, h => .bool ⟨r.gate, r.invert, h⟩
  | word w v, h => .word w ⟨v, fun {i} hi => h i hi⟩
  | number w v, h => .number w ⟨v, fun {i} hi => h i hi⟩

end Bundle

/-- A circuit, and the wires of the nodes that are done. -/
structure Build where
  gates : Gates
  done : Array (Option Bundle)
  fits : ∀ (i : Nat) (b : Bundle), done[i]? = some (some b) → b.Fits gates.decls.size

namespace Build

def empty (n : Nat) : Build where
  gates := .empty
  done := Array.replicate n none
  fits := by intro i b h; simp [Array.getElem?_replicate] at h

/-- The wires of a node, if it is done. -/
def wires (b : Build) (i : Nat) : Option (Wires b.gates) :=
  match h : b.done[i]? with
  | some (some w) => some (w.wires b.gates (b.fits i w h))
  | _ => none

/-- Set the wires of a node, given the rest of a build. -/
def extend {g : Gates} (done : Array (Option Bundle))
    (fits : ∀ (i : Nat) (b : Bundle), done[i]? = some (some b) → b.Fits g.decls.size) (i : Nat)
    (e : Extension g) : Build where
  gates := e.gates
  done := done.set! i (e.wires.map .ofWires)
  fits := by
    intro j w h
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h
    split at h
    · split at h
      · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp (Option.some.inj h)
        exact Bundle.fits_ofWires _
      · cases h
    · exact (fits j w h).mono e.extends_.size_le

/-- Make room for more nodes. -/
def extendNodes (more : Nat) : Build → Build
  | ⟨g, done, fits⟩ => ⟨g, done ++ Array.replicate more none, by
      intro i b h
      rw [Array.getElem?_append] at h
      split at h
      · exact fits i b h
      · simp [Array.getElem?_replicate] at h⟩

end Build

end Eremos.Circuit
