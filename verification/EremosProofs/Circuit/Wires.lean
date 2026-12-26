import Eremos.Circuit.Wires
import EremosProofs.Bridge
import EremosProofs.Linear
import EremosProofs.WordRules
import Lean.Data.RArray
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas

/-!
# Wires read the values of nodes

`w.Reads a v` says that the wires `w` give the value `v` if the inputs have the values `a`. The
theorem `build_reads` says that the wires of each node of a problem read the value that Logos gives
the node, whatever the steps were.
-/

namespace Eremos.Circuit

open Smtm Std.Sat Std.Tactic.BVDecide Std.Tactic.BVDecide.BVExpr.bitblast
open scoped Std.Sat.AIG

/-- The value of a word is the number that its bits stand for. -/
def Wires.Reads (a : BVBit → Bool) {g : Gates} : Wires g → SmtValue → Prop
  | .bool r, v => v = .Boolean ⟦g, r, a⟧
  | .word w bits, v => ∃ x : BitVec w, v = wordValue w x.toNat ∧
      ∀ i (hi : i < w), ⟦g, bits.get i hi, a⟧ = x.getLsbD i
  | .number w bits, v => ∃ x : BitVec w, v = .Numeral x.toInt ∧
      ∀ i (hi : i < w), ⟦g, bits.get i hi, a⟧ = x.getLsbD i

/-- The wires read the value, if there are any. -/
def Extension.Reads (a : BVBit → Bool) {g : Gates} (e : Extension g) (v : SmtValue) : Prop :=
  ∀ w, e.wires = some w → w.Reads a v

section

variable {a : BVBit → Bool} {g : Gates} {v : SmtValue}

theorem reads_here {w : Wires g} (h : w.Reads a v) : (Extension.here w).Reads a v := by
  intro w' h'; cases h'; exact h

theorem reads_ofBit {e : AIG.Entrypoint BVBit} {h : AIG.IsPrefix g.decls e.aig.decls}
    (hv : v = .Boolean ⟦e, a⟧) : (Extension.ofBit e h).Reads a v := by
  intro w' h'; cases h'; exact hv

theorem reads_ofWord {w : Nat} {e : AIG.RefVecEntry BVBit w}
    {h : AIG.IsPrefix g.decls e.aig.decls} (x : BitVec w) (hv : v = wordValue w x.toNat)
    (hx : ∀ i (hi : i < w), ⟦e.aig, e.vec.get i hi, a⟧ = x.getLsbD i) :
    (Extension.ofWord e h).Reads a v := by
  intro w' h'; cases h'; exact ⟨x, hv, hx⟩

theorem reads_ofNumber {w : Nat} {e : AIG.RefVecEntry BVBit w}
    {h : AIG.IsPrefix g.decls e.aig.decls} (x : BitVec w) (hv : v = .Numeral x.toInt)
    (hx : ∀ i (hi : i < w), ⟦e.aig, e.vec.get i hi, a⟧ = x.getLsbD i) :
    (Extension.ofNumber e h).Reads a v := by
  intro w' h'; cases h'; exact ⟨x, hv, hx⟩

/-- The bits of a word that is known as a number. -/
theorem reads_word {w n : Nat} {bits : AIG.RefVec g w} (h : (Wires.word w bits).Reads a (wordValue w n))
    (hn : n < 2 ^ w) :
    ∀ i (hi : i < w), ⟦g, bits.get i hi, a⟧ = (BitVec.ofNat w n).getLsbD i := by
  obtain ⟨x, hx, hbits⟩ := h
  obtain ⟨-, rfl⟩ := wordValue_inj hx
  simpa using hbits

theorem width_eq {w u n : Nat} {bits : AIG.RefVec g w}
    (h : (Wires.word w bits).Reads a (wordValue u n)) : w = u := by
  obtain ⟨x, hx, -⟩ := h
  exact (wordValue_inj hx).1.symm

@[simp] theorem get_pick {w : Nat} (bit : Nat → AIG.Ref g) (i : Nat) (hi : i < w) :
    ⟦g, (pick w bit).get i hi, a⟧ = ⟦g, bit i, a⟧ := by
  simp [pick, AIG.RefVec.get]

theorem denote_bitOr {w n : Nat} {bits : AIG.RefVec g w}
    (h : ∀ i (hi : i < w), ⟦g, bits.get i hi, a⟧ = n.testBit i) (i : Nat) (above : AIG.Ref g) :
    ⟦g, bitOr bits i above, a⟧ = if i < w then n.testBit i else ⟦g, above, a⟧ := by
  unfold bitOr
  split
  · exact h i ‹_›
  · rfl

/-! ## Integers -/

section

theorem denote_widen {u w : Nat} {x : BitVec u} {bits : AIG.RefVec g u}
    (h : ∀ i (hi : i < u), ⟦g, bits.get i hi, a⟧ = x.getLsbD i) (i : Nat) (hi : i < w) :
    ⟦g, (widen bits w).get i hi, a⟧ = (x.signExtend w).getLsbD i := by
  rw [widen, get_pick, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last]
  simp only [hi, decide_true, Bool.true_and]
  unfold bitOr
  split
  · exact h i ‹_›
  · split
    · exact h _ ‹_›
    · rw [AIG.denote_mkConstCached, BitVec.getLsbD_of_ge _ _ (by omega)]

theorem toInt_widen {u w : Nat} {x : BitVec u} (hw : u ≤ w) : (x.signExtend w).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le hw

/-- The bits of a word with the other sign. -/
theorem denote_flipSign {w : Nat} {x : BitVec w} {bits : AIG.RefVec g w}
    (h : ∀ i (hi : i < w), ⟦g, bits.get i hi, a⟧ = x.getLsbD i) (i : Nat) (hi : i < w) :
    ⟦g, (flipSign bits).get i hi, a⟧ = (BitVec.ofNat w (2 ^ (w - 1) + x.toNat)).getLsbD i := by
  rw [flipSign, get_pick, BitVec.getLsbD_ofNat]
  have hbit : ⟦g, bitOr bits i (g.mkConstCached false), a⟧ = x.getLsbD i := by
    rw [bitOr, dite_eq_left hi]; exact h i hi
  dsimp only
  split
  · next hlast =>
    obtain rfl : i = w - 1 := by omega
    rw [Nat.testBit_two_pow_add_eq]
    simp [hi, hbit, BitVec.getLsbD]
  · rw [hbit, Nat.testBit_two_pow_add_gt (by omega)]
    simp [hi, BitVec.getLsbD]

theorem toNat_flipSign {w : Nat} (hw : 0 < w) (x : BitVec w) :
    ((BitVec.ofNat w (2 ^ (w - 1) + x.toNat)).toNat : Int) = 2 ^ (w - 1) + x.toInt := by
  have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hx := x.isLt
  rw [BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have h2' : ((2 ^ (w - 1) : Nat) : Int) = 2 ^ (w - 1) := by push_cast; rfl
  rw [← h2']
  generalize 2 ^ (w - 1) = k at *
  split
  · rw [Nat.mod_eq_of_lt (by omega)]; push_cast; ring
  · rw [show k + x.toNat = (x.toNat - k) + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem isAtMost_reads {w : Nat} (hw : 0 < w) {x y : BitVec w} {b c : AIG.RefVec g w}
    (hb : ∀ i (hi : i < w), ⟦g, b.get i hi, a⟧ = x.getLsbD i)
    (hc : ∀ i (hi : i < w), ⟦g, c.get i hi, a⟧ = y.getLsbD i) :
    (isAtMost g b c).Reads a (.Boolean (decide (x.toInt ≤ y.toInt))) := by
  unfold isAtMost
  split
  next g₁ r h =>
  have := BVPred.mkUlt_denote_eq g _ _ ⟨flipSign c, flipSign b⟩ a (denote_flipSign hc) (denote_flipSign hb)
  rw [h] at this
  intro w' h'
  cases h'
  have hx := toNat_flipSign hw x
  have hy := toNat_flipSign hw y
  have hr : ⟦g₁, r.not, a⟧ = !⟦g₁, r, a⟧ := by simp
  rw [Wires.Reads, hr, this]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, Ne, BitVec.ult,
    decide_eq_true_eq]
  omega

theorem abs_toInt_le {u n : Nat} (x : BitVec u) (h : u - 1 ≤ n) : -2 ^ n ≤ x.toInt ∧ x.toInt ≤ 2 ^ n := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  have h3 : (2 : Int) ^ (u - 1) ≤ 2 ^ n := by exact_mod_cast Nat.pow_le_pow_right (by omega) h
  constructor <;> omega

theorem toInt_widen_add {u v : Nat} (x : BitVec u) (y : BitVec v) :
    (x.signExtend (max (max u v) 1 + 1) + y.signExtend (max (max u v) 1 + 1)).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add, toInt_widen (by omega), toInt_widen (by omega)]
  have hx := abs_toInt_le x (n := max (max u v) 1 - 1) (by omega)
  have hy := abs_toInt_le y (n := max (max u v) 1 - 1) (by omega)
  have hx' := x.toInt_lt
  have hy' := y.toInt_lt
  have hu : (2 : Int) ^ (u - 1) ≤ 2 ^ (max (max u v) 1 - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have hv : (2 : Int) ^ (v - 1) ≤ 2 ^ (max (max u v) 1 - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have hw : ((2 ^ (max (max u v) 1 + 1) : Nat) : Int) = 4 * 2 ^ (max (max u v) 1 - 1) := by
    push_cast
    rw [show max (max u v) 1 + 1 = (max (max u v) 1 - 1) + 2 by omega, pow_add]
    ring
  rw [Int.bmod_eq_of_le] <;> rw [hw] <;> omega

theorem toInt_widen_mul {u v : Nat} (x : BitVec u) (y : BitVec v) :
    (x.signExtend (max u 1 + max v 1) * y.signExtend (max u 1 + max v 1)).toInt = x.toInt * y.toInt := by
  rw [BitVec.toInt_mul, toInt_widen (by omega), toInt_widen (by omega)]
  have hx := abs_toInt_le x (n := max u 1 - 1) (by omega)
  have hy := abs_toInt_le y (n := max v 1 - 1) (by omega)
  have hw : ((2 ^ (max u 1 + max v 1) : Nat) : Int) = 4 * (2 ^ (max u 1 - 1) * 2 ^ (max v 1 - 1)) := by
    push_cast
    rw [show max u 1 + max v 1 = (max u 1 - 1) + (max v 1 - 1) + 2 by omega, pow_add, pow_add]
    ring
  have habs : |x.toInt * y.toInt| ≤ 2 ^ (max u 1 - 1) * 2 ^ (max v 1 - 1) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith [hx.1], hx.2⟩) (abs_le.2 ⟨by linarith [hy.1], hy.2⟩)
      (abs_nonneg _) (by positivity)
  have hpos : (0 : Int) < 2 ^ (max u 1 - 1) * 2 ^ (max v 1 - 1) := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 habs
  rw [Int.bmod_eq_of_le] <;> rw [hw] <;> omega

end

/-! ## Operators -/

section

variable {w x y : Nat} {b c : AIG.RefVec g w}

theorem denote_equalWords (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hb : ∀ i (hi : i < w), ⟦g, b.get i hi, a⟧ = (BitVec.ofNat w x).getLsbD i)
    (hc : ∀ i (hi : i < w), ⟦g, c.get i hi, a⟧ = (BitVec.ofNat w y).getLsbD i) :
    ⟦BVPred.mkEq g ⟨b, c⟩, a⟧ = decide (x = y) := by
  rw [BVPred.mkEq_denote_eq g ⟨b, c⟩ a _ _ hb hc, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq,
    ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]

theorem quotientWord_reads (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hb : ∀ i (hi : i < w), ⟦g, b.get i hi, a⟧ = (BitVec.ofNat w x).getLsbD i)
    (hc : ∀ i (hi : i < w), ⟦g, c.get i hi, a⟧ = (BitVec.ofNat w y).getLsbD i) :
    (quotientWord g b c).Reads a (wordValue w ((if y = 0 then 2 ^ w - 1 else x / y) % 2 ^ w)) := by
  unfold quotientWord
  split
  next g₁ q h =>
  dsimp only
  have h₁ : AIG.IsPrefix g.decls g₁.decls := by
    have := AIG.LawfulVecOperator.isPrefix_aig (f := blastUdiv) g ⟨b, c⟩
    rwa [h] at this
  have h₂ := AIG.LawfulOperator.isPrefix_aig (f := BVPred.mkEq) g₁
    ⟨c.cast h₁.size_le, blastConst g₁ 0⟩
  have hq : ∀ i (hi : i < w), ⟦g₁, q.get i hi, a⟧ =
      (BitVec.ofNat w x / BitVec.ofNat w y).getLsbD i := by
    have := denote_blastUdiv g _ _ a ⟨b, c⟩ hb hc
    rwa [h] at this
  have hz := denote_equalWords (a := a) (g := g₁) (b := c.cast h₁.size_le) (c := blastConst g₁ 0) hy
    (Nat.two_pow_pos w)
    (fun i hi => (AIG.denote.eq_of_isPrefix ⟨g, c.get i hi⟩ g₁ h₁).trans (hc i hi))
    (fun i hi => by rw [denote_blastConst]; rfl)
  refine reads_ofWord (if y = 0 then .allOnes w else .ofNat w x / .ofNat w y) ?_ ?_
  · congr 1
    split
    · simp
    · rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
        Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self x y) hx)]
  · intro i hi
    rw [AIG.RefVec.denote_ite]
    dsimp only
    rw [hz, denote_blastConst]
    by_cases hy0 : y = 0
    · simp [hy0]
    · simp only [hy0, decide_false, Bool.false_eq_true, ite_false]
      rw [← hq i hi]
      exact AIG.denote.eq_of_isPrefix ⟨g₁, q.get i hi⟩ _ h₂

/-! ### Products -/

theorem eq_of_same {r s : AIG.Ref g} (h : same r s = true) : r = s := by
  cases r; cases s
  simpa [same] using h

theorem denote_bit {x : BitVec w} (hb : ∀ i (hi : i < w), ⟦g, b.get i hi, a⟧ = x.getLsbD i) (i : Nat) :
    ⟦g, bitOr b i (g.mkConstCached false), a⟧ = x.getLsbD i := by
  unfold bitOr
  split
  · exact hb i ‹_›
  · rw [AIG.denote_mkConstCached, BitVec.getLsbD_of_ge _ _ (by omega)]

/-- The word with the bits of `r`, in a circuit with more gates. -/
theorem denote_cast {g₁ : Gates} (h : AIG.IsPrefix g.decls g₁.decls) {x : BitVec w}
    (hb : ∀ i (hi : i < w), ⟦g, b.get i hi, a⟧ = x.getLsbD i) (i : Nat) (hi : i < w) :
    ⟦g₁, (b.cast h.size_le).get i hi, a⟧ = x.getLsbD i :=
  (AIG.denote.eq_of_isPrefix ⟨g, b.get i hi⟩ g₁ h).trans (hb i hi)

theorem denote_bit_cast {g₁ : Gates} (h : AIG.IsPrefix g.decls g₁.decls) {r : AIG.Ref g} {p : Bool}
    (hr : ⟦g, r, a⟧ = p) : ⟦g₁, r.cast h.size_le, a⟧ = p :=
  (AIG.denote.eq_of_isPrefix ⟨g, r⟩ g₁ h).trans hr

theorem chooseWord_reads {x y : BitVec w} {s : AIG.Ref g}
    (hb : ∀ i (hi : i < w), ⟦g, b.get i hi, a⟧ = x.getLsbD i)
    (hc : ∀ i (hi : i < w), ⟦g, c.get i hi, a⟧ = y.getLsbD i) :
    (chooseWord g b c s).Reads a (wordValue w (if ⟦g, s, a⟧ then x else y).toNat) := by
  unfold chooseWord
  dsimp only
  refine reads_here ⟨_, rfl, fun i hi => ?_⟩
  rw [get_pick]
  split
  · next hsame =>
    rw [denote_bit_cast (AIG.LawfulVecOperator.isPrefix_aig (f := AIG.RefVec.ite) ..) (denote_bit hb i)]
    have := denote_bit (a := a) hb i
    rw [eq_of_same hsame, denote_bit hc] at this
    split
    · rfl
    · exact this.symm
  · next hne =>
    rw [bitOr, dite_eq_left hi, AIG.RefVec.denote_ite]
    simp only [get_pick, hne, Bool.false_eq_true, ite_false, denote_bit hb, denote_bit hc]
    split <;> rfl

theorem denote_negateIf {x : BitVec w} {s : AIG.Ref g} {p : Bool}
    (hb : ∀ i (hi : i < w), ⟦g, b.get i hi, a⟧ = x.getLsbD i) (hs : ⟦g, s, a⟧ = p) :
    ∀ i (hi : i < w), ⟦(negateIf g b s).gates, (negateIf g b s).bits.get i hi, a⟧ =
      (if p then -x else x).getLsbD i := by
  unfold negateIf
  dsimp only
  intro i hi
  refine (denote_blastAdd _ (if p then ~~~x else x) (.ofNat w p.toNat) a ⟨_, _⟩ (fun i hi => ?_)
    (fun i hi => ?_) i hi).trans ?_
  · rw [AIG.RefVec.denote_zip, AIG.denote_mkXorCached]
    dsimp only
    rw [hb, get_pick, hs]
    cases p <;> simp [hi]
  · rw [get_pick]
    split
    · next h0 =>
      subst h0
      rw [denote_bit_cast (.of (AIG.RefVec.zip_le_size ..) fun _ _ => AIG.RefVec.zip_decl_eq _ _ _ _ _) hs]
      cases p <;> simp [hi]
    · next h0 =>
      rw [AIG.denote_mkConstCached]
      have h1 : Nat.testBit 1 i = false :=
        Bool.eq_false_iff.2 (mt Nat.testBit_one_eq_true_iff_self_eq_zero.1 h0)
      cases p <;> simp [BitVec.getLsbD_ofNat, h1]
  · cases p <;> simp [BitVec.neg_eq_not_add]

theorem denote_signedProduct {x y : BitVec w} {s t : AIG.Ref g} {p q : Bool}
    (hb : ∀ i (hi : i < w), ⟦g, b.get i hi, a⟧ = x.getLsbD i)
    (hc : ∀ i (hi : i < w), ⟦g, c.get i hi, a⟧ = y.getLsbD i) (hs : ⟦g, s, a⟧ = p) (ht : ⟦g, t, a⟧ = q) :
    ∀ i (hi : i < w), ⟦(signedProduct g b c s t).gates, (signedProduct g b c s t).bits.get i hi, a⟧ =
      (x * y).getLsbD i := by
  unfold signedProduct
  dsimp only
  have hu := denote_negateIf hb hs
  generalize negateIf g b s = r₁ at hu ⊢
  have hv := denote_negateIf (denote_cast r₁.extends_ hc) (denote_bit_cast r₁.extends_ ht)
  generalize negateIf r₁.gates (c.cast _) (t.cast _) = r₂ at hv ⊢
  have hz := denote_blastMul _ _ _ a ⟨r₁.bits.cast r₂.extends_.size_le, r₂.bits⟩
    (denote_cast r₂.extends_ hu) hv
  have h₃ := isPrefix_trans (isPrefix_trans r₁.extends_ r₂.extends_)
    (AIG.LawfulVecOperator.isPrefix_aig (f := blastMul) _ ⟨r₁.bits.cast r₂.extends_.size_le, r₂.bits⟩)
  have ho := (AIG.denote_mkXorCached (assign := a) (input := ⟨_, _⟩)).trans
    (congrArg₂ Bool.xor (denote_bit_cast h₃ hs) (denote_bit_cast h₃ ht))
  have hr := denote_negateIf (denote_cast (AIG.LawfulOperator.isPrefix_aig (f := AIG.mkXorCached) ..) hz) ho
  intro i hi
  refine (hr i hi).trans ?_
  cases p <;> cases q <;> simp [BitVec.neg_mul, BitVec.mul_neg]

/-- If the bits from the one before `n` on are the same, then the others are enough. -/
theorem signExtend_low {n : Nat} {x : BitVec w} (hn : 0 < n)
    (h : ∀ i, n ≤ i → i < w → x.getLsbD i = x.getLsbD (n - 1)) : (x.setWidth n).signExtend w = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth]
  split
  · next hlt => simp [hi, hlt]
  · next hge => rw [h i (by omega) hi]; simp [hi, hn]

theorem repeats_sound {n : Nat} {x : BitVec w} (h : repeats b n = true)
    (hb : ∀ i (hi : i < w), ⟦g, b.get i hi, a⟧ = x.getLsbD i) (i : Nat) (hn : n ≤ i) (hi : i < w) :
    x.getLsbD i = x.getLsbD (n - 1) := by
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [Bool.or_eq_true, decide_eq_true_eq] at this
  have := eq_of_same (this.resolve_left (by omega))
  rw [← denote_bit hb i, this, denote_bit hb]

theorem denote_low {x : BitVec w} (hb : ∀ i (hi : i < w), ⟦g, b.get i hi, a⟧ = x.getLsbD i)
    (n i : Nat) (hi : i < n) :
    ⟦g, (pick n fun i => bitOr b i (g.mkConstCached false)).get i hi, a⟧ = (x.setWidth n).getLsbD i := by
  rw [get_pick, denote_bit hb, BitVec.getLsbD_setWidth]
  simp [hi]

theorem productWord_reads {x y : BitVec w}
    (hb : ∀ i (hi : i < w), ⟦g, b.get i hi, a⟧ = x.getLsbD i)
    (hc : ∀ i (hi : i < w), ⟦g, c.get i hi, a⟧ = y.getLsbD i) :
    (productWord g b c).Reads a (wordValue w (x * y).toNat) := by
  unfold productWord
  dsimp only
  generalize signedWidth b = n
  generalize signedWidth c = m
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨-, hn⟩, hm⟩, hrb⟩, hrc⟩ := h
    refine reads_here ⟨x * y, rfl, fun i hi => ?_⟩
    rw [denote_widen (denote_signedProduct (denote_widen (denote_low hb n)) (denote_widen (denote_low hc m))
      (denote_bit hb (n - 1)) (denote_bit hc (m - 1))) i hi]
    congr 1
    rw [BitVec.signExtend, toInt_widen_mul, BitVec.ofInt_mul]
    exact congrArg₂ (· * ·) (signExtend_low hn (repeats_sound hrb hb)) (signExtend_low hm (repeats_sound hrc hc))
  · split
    · exact reads_here ⟨x * y, rfl, denote_signedProduct hb hc rfl rfl⟩
    · exact reads_ofWord _ rfl (denote_blastMul g _ _ a ⟨b, c⟩ hb hc)

theorem testBit_number : ∀ (rs : List AIG.Fanin) (i : Nat),
    (rs.foldr (init := 0) fun (r : AIG.Fanin) n => 2 * n + r.invert.toNat).testBit i =
      (rs[i]?.map AIG.Fanin.invert).getD false
  | [], i => by simp
  | r :: rs, 0 => by cases h : r.invert <;> simp [Nat.testBit_zero, h]
  | r :: rs, i + 1 => by
    rw [List.foldr_cons, Nat.testBit_succ, List.getElem?_cons_succ, ← testBit_number rs i]
    congr 1
    cases r.invert <;> simp; omega

/-- Constant wires stand for the number. -/
theorem constant_eq (hy : y < 2 ^ w) {n : Nat} (h : constant? c = some n)
    (hc : ∀ i (hi : i < w), ⟦g, c.get i hi, a⟧ = (BitVec.ofNat w y).getLsbD i) : n = y := by
  unfold constant? at h
  split at h
  · next hall =>
    cases h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [← Array.foldr_toList, testBit_number]
    by_cases hi : i < w
    · have hzero : (c.refs[i]).gate = 0 := by
        simpa using Vector.all_eq_true.1 hall i hi
      have hbit := hc i hi
      have hget : c.get i hi = ⟨0, c.refs[i].invert, g.hzero⟩ := by
        simp [AIG.RefVec.get, hzero]
      rw [hget, AIG.denote_idx_false g.hconst, BitVec.getLsbD_ofNat] at hbit
      simp [hi, hbit]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega)
        (Nat.le_of_not_lt hi)))]
      simp [Nat.le_of_not_lt hi]
  · cases h

theorem wordBinary_reads (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hb : ∀ i (hi : i < w), ⟦g, b.get i hi, a⟧ = (BitVec.ofNat w x).getLsbD i)
    (hc : ∀ i (hi : i < w), ⟦g, c.get i hi, a⟧ = (BitVec.ofNat w y).getLsbD i) (f : WordBinary) :
    (wordBinary g b c f).Reads a (wordValue w (f.apply w x y % 2 ^ w)) := by
  have hx' := Nat.mod_eq_of_lt hx
  have hy' := Nat.mod_eq_of_lt hy
  cases f <;> simp only [wordBinary, WordBinary.apply]
  case and =>
    refine reads_ofWord (.ofNat w x &&& .ofNat w y) (by
      simp [hx', hy', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)]) fun i hi => ?_
    rw [AIG.RefVec.denote_zip, AIG.denote_mkAndCached, hb, hc, BitVec.getLsbD_and]
  case or =>
    refine reads_ofWord (.ofNat w x ||| .ofNat w y) (by
      simp [hx', hy', Nat.mod_eq_of_lt (Nat.or_lt_two_pow hx hy)]) fun i hi => ?_
    rw [AIG.RefVec.denote_zip, AIG.denote_mkOrCached, hb, hc, BitVec.getLsbD_or]
  case xor =>
    refine reads_ofWord (.ofNat w x ^^^ .ofNat w y) (by
      simp [hx', hy', Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx hy)]) fun i hi => ?_
    rw [AIG.RefVec.denote_zip, AIG.denote_mkXorCached, hb, hc, BitVec.getLsbD_xor]
  case add =>
    exact reads_ofWord (.ofNat w x + .ofNat w y) (by simp)
      (denote_blastAdd g _ _ a ⟨b, c⟩ hb hc)
  case mul =>
    rw [show x * y % 2 ^ w = (BitVec.ofNat w x * BitVec.ofNat w y).toNat by simp [Nat.mul_mod]]
    exact productWord_reads hb hc
  case udiv => exact quotientWord_reads hx hy hb hc
  case urem =>
    exact reads_ofWord (.ofNat w x % .ofNat w y) (by
      simp [hx', hy', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le x y) hx)])
      (denote_blastUmod g _ _ a ⟨b, c⟩ hb hc)
  case shl =>
    split
    · next n hn =>
      obtain rfl := constant_eq hy hn hc
      refine reads_here ⟨BitVec.ofNat w x <<< n, ?_, fun i hi => ?_⟩
      · rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hx', Nat.shiftLeft_eq]
        split
        · rfl
        · next h =>
          rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd]
          exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (Nat.le_of_not_lt h)) x
      · rw [shiftLeft, get_pick, BitVec.getLsbD_shiftLeft]
        split
        · next h => simp [h]
        · next h =>
          rw [bitOr, dite_eq_left (by omega : i - n < w), hb]
          simp [hi, h]
    refine reads_ofWord (BitVec.ofNat w x <<< BitVec.ofNat w y) ?_
      (denote_blastShiftLeft g ⟨w, b, c⟩ (.ofNat w x) (.ofNat w y) a hb hc)
    simp only [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hx', hy',
      Nat.shiftLeft_eq]
    split
    · rfl
    · next h =>
      rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd]
      exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (Nat.le_of_not_lt h)) x
  case lshr =>
    split
    · next n hn =>
      obtain rfl := constant_eq hy hn hc
      refine reads_here ⟨BitVec.ofNat w x >>> n, ?_, fun i hi => ?_⟩
      · rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hx', Nat.shiftRight_eq_div_pow]
        split
        · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx)]
        · next h =>
          rw [Nat.zero_mod, Nat.div_eq_of_lt]
          exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h))
      · rw [shiftRight, get_pick, BitVec.getLsbD_ushiftRight, bitOr]
        split
        · rw [hb]
        · next h => rw [AIG.denote_mkConstCached, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]
    refine reads_ofWord (BitVec.ofNat w x >>> BitVec.ofNat w y) ?_
      (denote_blastShiftRight g ⟨w, b, c⟩ (.ofNat w x) (.ofNat w y) a hb hc)
    simp only [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hx', hy',
      Nat.shiftRight_eq_div_pow]
    split
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx)]
    · next h =>
      rw [Nat.zero_mod, Nat.div_eq_of_lt]
      exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h))

end

/-- If the arguments' wires read their values, then the wires for the operator read its value. The
inputs, for operators that the circuit does not know, are a case of their own. -/
theorem circuit_reads {i : Nat} {sort : Option Srt} {op : Op} {ws : List (Wires g)}
    {us : List SmtValue} (hspec : op.Spec us v) (hargs : List.Forall₂ (·.Reads a ·) ws us)
    (hinputs : (inputs g i sort).Reads a v) : (circuit g i sort op ws).Reads a v := by
  unfold circuit
  split
  -- The Boolean operators.
  · cases hspec
    exact reads_here (by simp [Wires.Reads])
  · next r =>
    obtain _ | ⟨hr, _ | _⟩ := hargs
    cases hspec with | not => ?_
    cases hr
    exact reads_here (by simp [Wires.Reads])
  · next r s =>
    obtain _ | ⟨hr, _ | ⟨hs, _ | _⟩⟩ := hargs
    cases hspec with | and => ?_
    cases hr; cases hs
    exact reads_ofBit (by rw [AIG.denote_mkAndCached])
  · next r s =>
    obtain _ | ⟨hr, _ | ⟨hs, _ | _⟩⟩ := hargs
    cases hspec with | or => ?_
    cases hr; cases hs
    exact reads_ofBit (by rw [AIG.denote_mkOrCached])
  · next r s =>
    obtain _ | ⟨hr, _ | ⟨hs, _ | _⟩⟩ := hargs
    cases hspec with | eq h hb => ?_
    cases hr; cases hs
    refine reads_ofBit ?_
    rw [AIG.denote_mkBEqCached]
    congr 1
    rw [Bool.eq_iff_iff, hb]
    simp
  · next u b w c =>
    split
    · next h =>
      subst h
      obtain _ | ⟨⟨x, hx, hb⟩, _ | ⟨⟨y, hy, hc⟩, _ | _⟩⟩ := hargs
      cases hspec with | eq h hiff => ?_
      refine reads_ofBit ?_
      rw [BVPred.mkEq_denote_eq g ⟨b, c⟩ a x y hb hc]
      congr 1
      rw [Bool.eq_iff_iff, hiff, hx, hy, beq_iff_eq]
      constructor
      · intro h; exact BitVec.eq_of_toNat_eq (wordValue_inj h).2
      · rintro rfl; rfl
    · exact hinputs
  · next c r s =>
    obtain _ | ⟨hc, _ | ⟨hr, _ | ⟨hs, _ | _⟩⟩⟩ := hargs
    cases hspec with | ite h => ?_
    cases hc; cases hr; cases hs
    refine reads_ofBit ?_
    rw [AIG.denote_mkIfCached]
    split <;> rfl
  · next c u b w b' =>
    split
    · next h =>
      subst h
      obtain _ | ⟨hc, _ | ⟨⟨x, hx, hb⟩, _ | ⟨⟨y, hy, hb'⟩, _ | _⟩⟩⟩ := hargs
      cases hspec with | ite h => ?_
      cases hc
      have := chooseWord_reads (s := c) hb hb'
      split
      · next hc => rw [hx]; simpa [hc] using this
      · next hc => rw [hy]; simpa [hc] using this
    · exact hinputs
  -- The operators on words.
  · next w n =>
    cases hspec with | word h => ?_
    exact reads_here ⟨.ofNat w n, by simp [Nat.mod_eq_of_lt h], fun i hi => denote_blastConst ..⟩
  · next w b =>
    obtain _ | ⟨hb, _ | _⟩ := hargs
    cases hspec with | @wordUnary _ _ x hx => ?_
    obtain rfl := width_eq hb
    refine reads_ofWord (~~~ .ofNat w x) ?_ fun i hi => ?_
    · simp only [WordUnary.apply, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
      rw [Nat.mod_eq_of_lt (by omega)]
    · rw [denote_blastNot, reads_word hb hx]
      simp [hi]
  · next w b =>
    obtain _ | ⟨hb, _ | _⟩ := hargs
    cases hspec with | @wordUnary _ _ x hx => ?_
    obtain rfl := width_eq hb
    refine reads_ofWord (- .ofNat w x) ?_
      (denote_blastNeg g _ b a (reads_word hb hx))
    simp [WordUnary.apply, BitVec.toNat_neg, Nat.mod_eq_of_lt hx]
  · next f _ u b w c =>
    split
    · next h =>
      subst h
      obtain _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩ := hargs
      cases hspec with | wordBinary hx hy => ?_
      obtain rfl := width_eq hb
      exact wordBinary_reads hx hy (reads_word hb hx) (reads_word hc hy) f
    · exact hinputs
  · next u b w c =>
    split
    · next h =>
      subst h
      obtain _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩ := hargs
      cases hspec with | @wordLt _ x y hx hy => ?_
      obtain rfl := width_eq hb
      refine reads_ofBit ?_
      rw [BVPred.mkUlt_denote_eq g _ _ ⟨b, c⟩ a (reads_word hb hx) (reads_word hc hy)]
      simp [BitVec.ult, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    · exact hinputs
  · next u b w c =>
    obtain _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩ := hargs
    cases hspec with | @concat _ _ x y hx hy => ?_
    obtain rfl := width_eq hb
    obtain rfl := width_eq hc
    refine reads_here ⟨.ofNat _ (x * 2 ^ w + y), by simp, fun i hi => ?_⟩
    have hb := reads_word hb hx
    have hc := reads_word hc hy
    simp only [BitVec.getLsbD_ofNat] at hb hc
    rw [get_pick, denote_bitOr (n := y) (fun i hi => by rw [hc i hi]; simp [hi]),
      denote_bitOr (n := x) (fun i hi => by rw [hb i hi]; simp [hi]), BitVec.getLsbD_ofNat,
      Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hy]
    split
    · simp [hi]
    · rw [ite_eq_left (by omega)]
      simp [hi]
  · next h l w b =>
    obtain _ | ⟨hb, _ | _⟩ := hargs
    cases hspec with | @extract _ _ _ x hl hh hx => ?_
    obtain rfl := width_eq hb
    refine reads_here ⟨.ofNat _ (x / 2 ^ l), by simp, fun i hi => ?_⟩
    have hb := reads_word hb hx
    simp only [BitVec.getLsbD_ofNat] at hb
    rw [get_pick, denote_bitOr (n := x) (fun i hi => by rw [hb i hi]; simp [hi]),
      BitVec.getLsbD_ofNat, ite_eq_left (by omega), Nat.testBit_div_two_pow, Nat.add_comm]
    simp [hi]
  · next k w b =>
    obtain _ | ⟨hb, _ | _⟩ := hargs
    cases hspec with | @zeroExtend _ _ x hx => ?_
    obtain rfl := width_eq hb
    refine reads_here ⟨.ofNat _ x, by simp, fun i hi => ?_⟩
    have hb := reads_word hb hx
    simp only [BitVec.getLsbD_ofNat] at hb
    rw [get_pick, denote_bitOr (n := x) (fun i hi => by rw [hb i hi]; simp [hi]),
      BitVec.getLsbD_ofNat, AIG.denote_mkConstCached]
    split
    · simp [hi]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp
  · next k w b =>
    obtain _ | ⟨hb, _ | _⟩ := hargs
    cases hspec with | @signExtend _ _ x hx => ?_
    obtain rfl := width_eq hb
    refine reads_here ⟨.ofNat _ (signExtend w k x), by simp, fun i hi => ?_⟩
    have hb := reads_word hb hx
    simp only [BitVec.getLsbD_ofNat] at hb
    rw [get_pick, denote_bitOr (n := x) (fun i hi => by rw [hb i hi]; simp [hi]),
      denote_bitOr (n := x) (fun i hi => by rw [hb i hi]; simp [hi]), BitVec.getLsbD_ofNat,
      AIG.denote_mkConstCached, testBit_signExtend k hx]
    by_cases h : i < w
    · rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt h) with rfl | h'
      · simp [h, hi]
      · simp [h, h', hi]
    · rw [ite_eq_right h, ite_eq_right (by omega : ¬ i < w - 1)]
      split
      · simp [hi]
      · simp [Nat.eq_zero_of_not_pos (by omega : ¬ 0 < w)] at hx ⊢
        simp [hx]
  -- The operators on integers.
  · next k =>
    dsimp only
    split
    · next h =>
      cases hspec
      exact reads_here ⟨.ofInt _ k, by rw [BitVec.toInt_ofInt_eq_self h.1 h.2.1 h.2.2],
        fun i hi => denote_blastConst ..⟩
    · exact hinputs
  · next c u b w b' =>
    obtain _ | ⟨hc, _ | ⟨⟨x, hx, hb⟩, _ | ⟨⟨y, hy, hb'⟩, _ | _⟩⟩⟩ := hargs
    cases hspec with | ite h => ?_
    cases hc
    refine reads_ofNumber (if ⟦g, c, a⟧ then x.signExtend _ else y.signExtend _) ?_ fun i hi => ?_
    · split
      · rw [toInt_widen (by omega)]; exact hx
      · rw [toInt_widen (by omega)]; exact hy
    · rw [AIG.RefVec.denote_ite]
      dsimp only
      split
      · exact denote_widen hb i hi
      · exact denote_widen hb' i hi
  · next u b w c =>
    obtain _ | ⟨⟨x, hx, hb⟩, _ | ⟨⟨y, hy, hc⟩, _ | _⟩⟩ := hargs
    cases hspec with | eq h hiff => ?_
    refine reads_ofBit ?_
    rw [BVPred.mkEq_denote_eq g ⟨widen b (max u w), widen c (max u w)⟩ a _ _ (denote_widen hb)
      (denote_widen hc)]
    congr 1
    rw [Bool.eq_iff_iff, hiff, hx, hy, beq_iff_eq, ← BitVec.toInt_inj, toInt_widen (by omega),
      toInt_widen (by omega), SmtValue.Numeral.injEq]
  · next u b w c =>
    obtain _ | ⟨⟨x, hx, hb⟩, _ | ⟨⟨y, hy, hc⟩, _ | _⟩⟩ := hargs
    cases hspec with | le => ?_
    cases hx; cases hy
    have := isAtMost_reads (g := g) (w := max (max u w) 1) (by omega) (denote_widen hb) (denote_widen hc)
    rwa [toInt_widen (by omega), toInt_widen (by omega)] at this
  · next u b w c =>
    obtain _ | ⟨⟨x, hx, hb⟩, _ | ⟨⟨y, hy, hc⟩, _ | _⟩⟩ := hargs
    cases hspec with | add => ?_
    cases hx; cases hy
    exact reads_ofNumber _ (by rw [toInt_widen_add]) (denote_blastAdd g _ _ a ⟨_, _⟩ (denote_widen hb)
      (denote_widen hc))
  · next u b w c =>
    obtain _ | ⟨⟨x, hx, hb⟩, _ | ⟨⟨y, hy, hc⟩, _ | _⟩⟩ := hargs
    cases hspec with | mul => ?_
    cases hx; cases hy
    exact reads_ofNumber _ (by rw [toInt_widen_mul]) (denote_blastMul g _ _ a ⟨_, _⟩ (denote_widen hb)
      (denote_widen hc))
  · exact hinputs

end

/-! ## Inputs -/

/-- The bits of a value. -/
def bitsOf : SmtValue → BVExpr.PackedBitVec
  | .Boolean b => ⟨.ofBool b⟩
  | .Binary w n => ⟨.ofNat w.toNat n.toNat⟩
  | _ => ⟨(0 : BitVec 0)⟩

theorem inputs_reads {g : Gates} {i : Nat} {sort : Option Srt} {v : SmtValue}
    (inputs_ : BVExpr.Assignment) (hi : inputs_.get i = bitsOf v)
    (hv : ∀ s, sort = some s → __smtx_typeof_value v = s.toSmt) :
    (inputs g i sort).Reads inputs_.toAIGAssignment v := by
  unfold inputs
  split
  · obtain ⟨b, rfl⟩ := eq_boolean_of_typeof (hv _ rfl)
    refine reads_ofBit ?_
    rw [AIG.denote_mkAtomCached, BVExpr.Assignment.toAIGAssignment_apply]
    dsimp only
    rw [hi]
    simp [bitsOf]
  · next w =>
    obtain ⟨n, hn, rfl⟩ := eq_wordValue_of_typeof (hv _ rfl)
    refine reads_ofWord (.ofNat w n) (by simp [Nat.mod_eq_of_lt hn]) fun j hj => ?_
    rw [denote_blastVar, BVExpr.eval]
    dsimp only
    rw [show inputs_.get i = ⟨.ofNat w n⟩ from hi]
    simp
  · intro w h; cases h

/-! ## Builds -/

theorem Bundle.reads_mono {a : BVBit → Bool} {g g' : Gates} {v : SmtValue}
    (h : AIG.IsPrefix g.decls g'.decls) : {u : Bundle} → (hu : u.Fits g.decls.size) →
      (hu' : u.Fits g'.decls.size) → (u.wires g hu).Reads a v → (u.wires g' hu').Reads a v
  | .bool r, hu, _, hv => by
    rw [Bundle.wires, Wires.Reads] at hv ⊢
    rw [hv]
    exact congrArg _ (AIG.denote.eq_of_isPrefix ⟨g, ⟨r.gate, r.invert, hu⟩⟩ g' h).symm
  | .word w bits, hu, _, ⟨x, hx, hv⟩ | .number w bits, hu, _, ⟨x, hx, hv⟩ => ⟨x, hx, fun i hi =>
      (AIG.denote.eq_of_isPrefix ⟨g, ⟨bits[i].gate, bits[i].invert, hu i hi⟩⟩ g' h).trans (hv i hi)⟩

theorem Bundle.wires_ofWires {g : Gates} : (w : Wires g) → (h : (ofWires w).Fits g.decls.size) →
    (ofWires w).wires g h = w
  | .bool r, _ => by simp [ofWires, wires]
  | .word _ _, _ => rfl
  | .number _ _, _ => rfl

namespace Build

theorem wires_eq_some {b : Build} {i : Nat} {w : Wires b.gates} (h : b.wires i = some w) :
    ∃ u, ∃ hu : b.done[i]? = some (some u), w = u.wires b.gates (b.fits i u hu) := by
  unfold wires at h
  split at h
  · cases h; exact ⟨_, ‹_›, rfl⟩
  · cases h

theorem wires_of_done {b : Build} {i : Nat} {u : Bundle} (hu : b.done[i]? = some (some u)) :
    b.wires i = some (u.wires b.gates (b.fits i u hu)) := by
  unfold wires
  split
  · next h => cases hu.symm.trans h; rfl
  · next h => exact absurd hu (h u)

/-- The wires of every node that is done read its value. -/
def Reads (a : BVBit → Bool) (value : Nat → SmtValue) (b : Build) : Prop :=
  ∀ i w, b.wires i = some w → w.Reads a (value i)

variable {a : BVBit → Bool} {value : Nat → SmtValue}

theorem reads_empty (n : Nat) : (empty n).Reads a value := by
  intro i w h
  obtain ⟨u, hu, -⟩ := wires_eq_some h
  simp [empty, Array.getElem?_replicate] at hu

theorem reads_extend {g : Gates} {done : Array (Option Bundle)}
    {fits : ∀ (i : Nat) (b : Bundle), done[i]? = some (some b) → b.Fits g.decls.size} {i : Nat}
    {e : Extension g} (h : (Build.mk g done fits).Reads a value) (he : e.Reads a (value i)) :
    (extend done fits i e).Reads a value := by
  intro j w hw
  obtain ⟨u, hu, rfl⟩ := wires_eq_some hw
  have hu' : (done.set! i (e.wires.map .ofWires))[j]? = some (some u) := hu
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hu'
  split at hu'
  · next hij =>
    subst hij
    split at hu'
    · obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.mp (Option.some.inj hu')
      have := he w hw'
      rw [← Bundle.wires_ofWires w (Bundle.fits_ofWires w)] at this
      exact this
    · cases hu'
  · exact Bundle.reads_mono e.extends_ (fits j u hu') _ (h j _ (wires_of_done hu'))

end Build

end Eremos.Circuit
