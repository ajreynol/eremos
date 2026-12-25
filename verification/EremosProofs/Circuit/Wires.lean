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
    exact reads_ofWord (.ofNat w x * .ofNat w y) (by simp [Nat.mul_mod])
      (denote_blastMul g _ _ a ⟨b, c⟩ hb hc)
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
      refine reads_ofWord (if ⟦g, c, a⟧ then x else y) ?_ fun i hi => ?_
      · split <;> assumption
      · rw [AIG.RefVec.denote_ite]
        dsimp only
        split
        · exact hb i hi
        · exact hb' i hi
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
  | .word w bits, hu, _, ⟨x, hx, hv⟩ => ⟨x, hx, fun i hi =>
      (AIG.denote.eq_of_isPrefix ⟨g, ⟨bits[i].gate, bits[i].invert, hu i hi⟩⟩ g' h).trans (hv i hi)⟩

theorem Bundle.wires_ofWires {g : Gates} : (w : Wires g) → (h : (ofWires w).Fits g.decls.size) →
    (ofWires w).wires g h = w
  | .bool r, _ => by simp [ofWires, wires]
  | .word _ _, _ => rfl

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

/-- What is known about the nodes is true. -/
def Holds (value : Nat → SmtValue) (known : Array (Option Bool)) : Prop :=
  ∀ (i : Nat) (b : Bool), known[i]? = some (some b) → value i = .Boolean b

theorem holds_set {value : Nat → SmtValue} {known : Array (Option Bool)} (h : Holds value known)
    {i : Nat} {b : Bool} (hb : value i = .Boolean b) : Holds value (known.set! i (some b)) := by
  intro j c hc
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hc
  split at hc
  · next hij =>
    subst hij
    split at hc
    · cases hc; exact hb
    · cases hc
  · exact h j c hc

theorem spec_not {u : SmtValue} {b : Bool} (h : Op.Spec .not [u] (.Boolean b)) :
    u = .Boolean !b := by
  cases h; simp

theorem spec_and {u v r : SmtValue} (h : Op.Spec .and [u, v] r) (hr : r = .Boolean true) :
    u = .Boolean true ∧ v = .Boolean true := by
  cases h
  simpa using hr

theorem spec_or {u v r : SmtValue} (h : Op.Spec .or [u, v] r) (hr : r = .Boolean false) :
    u = .Boolean false ∧ v = .Boolean false := by
  cases h
  simpa using hr

theorem spec_equal {u v r : SmtValue} (h : Op.Spec .eq [u, v] r) (hr : r = .Boolean true) :
    u = v := by
  cases h with | eq _ hiff => exact hiff.1 (by simpa using hr)

theorem forall₂_of_mapM {α β : Type} {f : α → Option β} : {l : List α} → {l' : List β} →
    l.mapM f = some l' → List.Forall₂ (fun b a => f a = some b) l' l
  | [], l', h => by cases h; exact .nil
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, l', hl, rfl⟩ := h
    exact .cons hb (forall₂_of_mapM hl)

section

variable {p : Problem} (hp : p.wellFormed = true) {M : SmtModel} (hM : model_wf M)
include hp hM

theorem facts_hold (htrue : p.True M) : Holds (p.den M) (facts p) := by
  unfold facts
  have hstart : Holds (p.den M) (p.asserts.foldl (init := Array.replicate p.nodes.size none)
      fun known a => known.set! a (some true)) := by
    rw [← Array.foldl_toList]
    have : ∀ a ∈ p.asserts.toList, p.den M a = .Boolean true :=
      fun a ha => htrue a (Array.mem_toList_iff.1 ha)
    revert this
    generalize hs : (Array.replicate p.nodes.size none : Array (Option Bool)) = start
    have h0 : Holds (p.den M) start := by
      intro i b h; simp [← hs, Array.getElem?_replicate] at h
    clear hs
    generalize p.asserts.toList = l
    induction l generalizing start with
    | nil => exact fun _ => h0
    | cons a l ih =>
      intro h
      simp only [List.mem_cons, forall_eq_or_imp] at h
      exact ih _ (holds_set h0 h.1) h.2
  revert hstart
  generalize p.asserts.foldl (init := Array.replicate p.nodes.size none)
    (fun known a => known.set! a (some true)) = known
  generalize p.nodes.size = n
  induction n generalizing known with
  | zero => exact id
  | succ i ih =>
    intro h
    unfold facts.go
    have hspec : ∀ n b, p.nodes[i]? = some n → known[i]? = some (some b) →
        n.op.Spec (n.args.map (p.den M)) (.Boolean b) := by
      intro n b hn hb
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 hn
      rw [← h i b hb]
      exact p.spec hp hM hi
    refine ih _ ?_
    split
    · next hn hk => exact holds_set h (spec_not (hspec _ _ hn hk))
    · next hn hk =>
      have := spec_and (hspec _ _ hn hk) rfl
      exact holds_set (holds_set h this.1) this.2
    · next hn hk =>
      have := spec_or (hspec _ _ hn hk) rfl
      exact holds_set (holds_set h this.1) this.2
    · exact h

/-- A step keeps it true. -/
theorem step_reads {inputs_ : BVExpr.Assignment}
    (hinputs : ∀ i, i < p.nodes.size → inputs_.get i = bitsOf (p.den M i))
    {known : Array (Option Bool)} (hknown : Holds (p.den M) known) {b : Build}
    (h : b.Reads inputs_.toAIGAssignment (p.den M)) (s : Step) :
    (b.step p p.sorts known s).Reads inputs_.toAIGAssignment (p.den M) := by
  obtain ⟨g, done, fits⟩ := b
  cases s <;> dsimp only [Build.step]
  case node i =>
    split
    · exact h
    · next n hn =>
      obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
      have hsort : (inputs g i (p.sorts[i]?.join)).Reads inputs_.toAIGAssignment (p.den M i) := by
        refine inputs_reads inputs_ (hinputs i hi) fun s hs => p.typeof_den hM ?_
        rw [Problem.sortOf, Array.getD_eq_getD_getElem?]
        cases hget : p.sorts[i]? <;> simp_all
      split
      · next args hargs =>
        have := p.spec hp hM hi
        rw [hn] at this
        refine Build.reads_extend h (circuit_reads this ?_ hsort)
        rw [List.forall₂_map_right_iff]
        exact (forall₂_of_mapM hargs).imp fun w a hw => h a w hw
      · exact Build.reads_extend h hsort
  case same i j c =>
    split
    · next hc =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      have hspec : ∀ n, p.nodes[c]? = some n → n.op.Spec (n.args.map (p.den M)) (p.den M c) := by
        intro n hn
        obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 hn
        exact p.spec hp hM hi
      have hvalue := hknown c true hc.1
      have heq : p.den M i = p.den M j := by
        rcases hc.2 with hn | hn
        · exact spec_equal (hspec _ hn) hvalue
        · exact (spec_equal (hspec _ hn) hvalue).symm
      refine Build.reads_extend h fun w hw => ?_
      rw [heq]
      exact h j w hw
    · exact h
  case known i =>
    split
    · next v hv =>
      refine Build.reads_extend h (reads_here ?_)
      rw [Wires.Reads, AIG.denote_mkConstCached]
      exact hknown i v hv
    · exact h

/-- For some inputs, the wires of every node read its value, whatever the steps are. -/
theorem build_reads {known : Array (Option Bool)} (hknown : Holds (p.den M) known)
    (steps : Array Step) :
    ∃ a, (build p p.sorts known steps).Reads a (p.den M) := by
  -- One more entry, because an assignment has at least one.
  refine ⟨BVExpr.Assignment.toAIGAssignment
    (.ofFn (fun i : Fin (p.nodes.size + 1) => bitsOf (p.den M i)) (Nat.succ_pos _)), ?_⟩
  refine Array.foldl_induction (motive := fun _ b => Build.Reads _ (p.den M) b)
    (Build.reads_empty _) fun k b h => ?_
  split
  · exact h
  refine step_reads hp hM (fun i hi => ?_) hknown h _
  exact Lean.RArray.get_ofFn (fun i : Fin (p.nodes.size + 1) => bitsOf (p.den M i))
    (Nat.succ_pos _) ⟨i, by omega⟩

end

end Eremos.Circuit
