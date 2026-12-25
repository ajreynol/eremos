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

end Extension

/-- A word made of any wires. -/
def pick {g : Gates} (w : Nat) (bit : Nat → AIG.Ref g) : AIG.RefVec g w where
  refs := .ofFn fun i => .mk (bit i).gate (bit i).invert
  hrefs := by intro i hi; simpa using (bit i).hgate

/-- Bit `i` of a word, or a zero above it. -/
@[inline] def bitOr {g : Gates} {w : Nat} (v : AIG.RefVec g w) (i : Nat) (above : AIG.Ref g) :
    AIG.Ref g :=
  if h : i < w then v.get i h else above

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

def wordBinary : WordBinary → Extension g
  | .and => bitwise g a b AIG.mkAndCached
  | .or => bitwise g a b AIG.mkOrCached
  | .xor => bitwise g a b AIG.mkXorCached
  | .add => .ofWord (blastAdd g ⟨a, b⟩) (AIG.LawfulVecOperator.isPrefix_aig (f := blastAdd) ..)
  | .mul => .ofWord (blastMul g ⟨a, b⟩) (AIG.LawfulVecOperator.isPrefix_aig (f := blastMul) ..)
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
    if h : v = u then
      .ofWord (AIG.RefVec.ite g ⟨c, a, h ▸ b⟩)
        (AIG.LawfulVecOperator.isPrefix_aig (f := AIG.RefVec.ite) ..)
    else inputs g i sort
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
  | _, _ => inputs g i sort

/-! ## The nodes of a problem -/

/-- Wires, but in no circuit in particular. -/
inductive Bundle where
  | bool (r : AIG.Fanin)
  | word (width : Nat) (bits : Vector AIG.Fanin width)

namespace Bundle

/-- Whether a circuit with `n` gates has the wires. -/
def Fits (n : Nat) : Bundle → Prop
  | bool r => r.gate < n
  | word w v => ∀ i, (h : i < w) → v[i].gate < n

theorem Fits.mono {m n : Nat} (h : m ≤ n) : {b : Bundle} → b.Fits m → b.Fits n
  | bool _, hb => Nat.lt_of_lt_of_le hb h
  | word _ _, hb => fun i hi => Nat.lt_of_lt_of_le (hb i hi) h

def ofWires {g : Gates} : Wires g → Bundle
  | .bool r => .bool (.mk r.gate r.invert)
  | .word w v => .word w v.refs

theorem fits_ofWires {g : Gates} : (w : Wires g) → (ofWires w).Fits g.decls.size
  | .bool r => by simpa [ofWires, Fits] using r.hgate
  | .word _ v => fun _ hi => v.hrefs hi

def wires (g : Gates) : (b : Bundle) → b.Fits g.decls.size → Wires g
  | bool r, h => .bool ⟨r.gate, r.invert, h⟩
  | word w v, h => .word w ⟨v, fun {i} hi => h i hi⟩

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

end Build

/-- What to do next for a circuit. The order is up to a search, which can also use an equation to
replace a variable. -/
inductive Step where
  /-- Build the circuit for a node, if its arguments are done, and otherwise add inputs for it. -/
  | node (i : Nat)
  /-- Use the wires of `j` for `i`, because the node `because` says that they are equal. -/
  | same (i j because : Nat)
  /-- The value of a Boolean node is known. -/
  | known (i : Nat)

/-- What is known about the nodes, given that the assertions are true: their arguments are true if
an `and` is true, and so on. -/
def facts (p : Problem) : Array (Option Bool) :=
  let start := p.asserts.foldl (init := Array.replicate p.nodes.size none) fun known a =>
    known.set! a (some true)
  go p.nodes.size start
where
  go : Nat → Array (Option Bool) → Array (Option Bool)
    | 0, known => known
    | i + 1, known => go i <| match p.nodes[i]?, known[i]? with
      | some ⟨.not, [a]⟩, some (some b) => known.set! a (some !b)
      | some ⟨.and, [a, b]⟩, some (some true) => (known.set! a (some true)).set! b (some true)
      | some ⟨.or, [a, b]⟩, some (some false) => (known.set! a (some false)).set! b (some false)
      | _, _ => known

/-- The build after a step. -/
def Build.step (p : Problem) (sorts : Array (Option Srt)) (known : Array (Option Bool)) :
    Build → Step → Build
  | ⟨g, done, fits⟩, .node i =>
    match p.nodes[i]? with
    | none => ⟨g, done, fits⟩
    | some n =>
      let sort := sorts[i]?.join
      match n.args.mapM (wires ⟨g, done, fits⟩) with
      | some args => extend done fits i (circuit g i sort n.op args)
      | none => extend done fits i (inputs g i sort)
  | ⟨g, done, fits⟩, .same i j a =>
    if known[a]? == some (some true) &&
        (p.nodes[a]? == some ⟨.eq, [i, j]⟩ || p.nodes[a]? == some ⟨.eq, [j, i]⟩) then
      extend done fits i ⟨g, .rfl, wires ⟨g, done, fits⟩ j⟩
    else ⟨g, done, fits⟩
  | ⟨g, done, fits⟩, .known i =>
    match known[i]? with
    | some (some v) => extend done fits i (.here (.bool (g.mkConstCached v)))
    | _ => ⟨g, done, fits⟩

/-- Circuits with more gates than this take too much memory. -/
def maxGates : Nat := 5000000

/-- The build after all steps, or after some if it gets too large. -/
def build (p : Problem) (sorts : Array (Option Srt)) (known : Array (Option Bool))
    (steps : Array Step) : Build :=
  steps.foldl (init := .empty p.nodes.size) fun b s =>
    if b.gates.decls.size > maxGates then b else b.step p sorts known s

end Eremos.Circuit
