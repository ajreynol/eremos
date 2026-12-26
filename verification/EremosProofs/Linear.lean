import Eremos.Linear
import EremosProofs.Equality
import Mathlib.Data.Int.ModEq

/-!
# Linear arithmetic is sound

`numOf v i` is the number that the value of term `i` stands for, or `0` if it stands
for none. Every node equals its linear expression (`linears_sound`), every inequality
taken from the domains holds (`inequality_sound`), and so does every sum of them.
-/

namespace Eremos

open Smtm

def numOf (v : Nat → SmtValue) (i : Nat) : Int := (num? (v i)).getD 0

namespace Linear

/-- The value of an expression. -/
def evalTerms (f : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (i, a) :: as => a * f i + evalTerms f as

def eval (f : Nat → Int) (x : Linear) : Int := x.const + evalTerms f x.terms

variable (f : Nat → Int)

@[simp] theorem eval_term (i : Nat) : (term i).eval f = f i := by simp [term, eval, evalTerms]

theorem evalTerms_merge (as bs : List (Nat × Int)) :
    evalTerms f (merge as bs) = evalTerms f as + evalTerms f bs := by
  fun_induction merge as bs with
  | case1 => simp [evalTerms]
  | case2 => simp [evalTerms]
  | case3 i a as j b bs h ih => simp only [evalTerms] at ih ⊢; rw [ih]; ring
  | case4 i a as j b bs h h' ih => simp only [evalTerms] at ih ⊢; rw [ih]; ring
  | case5 i a as j b bs h h' h0 ih =>
    obtain rfl : i = j := by omega
    simp only [evalTerms]
    rw [ih, show b = -a by omega]; ring
  | case6 i a as j b bs h h' h0 ih =>
    obtain rfl : i = j := by omega
    simp only [evalTerms]
    rw [ih]; ring

@[simp] theorem eval_add (x y : Linear) : (x.add y).eval f = x.eval f + y.eval f := by
  simp only [add, eval, evalTerms_merge]; ring

@[simp] theorem eval_scale (k : Int) (x : Linear) : (x.scale k).eval f = k * x.eval f := by
  unfold scale
  split
  · next h => simp [h, eval, evalTerms]
  · have : ∀ as : List (Nat × Int),
        evalTerms f (as.map fun (i, a) => (i, k * a)) = k * evalTerms f as := by
      intro as
      induction as with
      | nil => simp [evalTerms]
      | cons a as ih => simp only [List.map_cons, evalTerms, ih]; ring
    simp only [eval, this]; ring

theorem eval_of_terms {x : Linear} (h : x.terms = []) : x.eval f = x.const := by
  simp [eval, h, evalTerms]

@[simp] theorem eval_sub (x y : Linear) : (x.sub y).eval f = x.eval f - y.eval f := by
  simp only [sub, eval_add, eval_scale]; ring

@[simp] theorem eval_const (k : Int) : ({ const := k } : Linear).eval f = k := by
  simp [eval, evalTerms]

theorem tighten_nonneg {x : Linear} (h : 0 ≤ x.eval f) : 0 ≤ x.tighten.eval f := by
  unfold tighten
  dsimp only
  split
  · exact h
  · next hg =>
    split
    · next hdvd =>
      have hg : (0 : Int) < x.divisor := by omega
      generalize (x.divisor : Int) = g at hg hdvd
      have hterms : evalTerms f x.terms =
          g * evalTerms f (x.terms.map fun (i, a) => (i, a / g)) := by
        generalize x.terms = as at hdvd
        induction as with
        | nil => simp [evalTerms]
        | cons a as ih =>
          simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hdvd
          simp only [List.map_cons, evalTerms, ih hdvd.2]
          have : a.2 = g * (a.2 / g) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdvd.1)).symm
          calc a.2 * f a.1 + _ = g * (a.2 / g) * f a.1 + _ := by rw [← this]
            _ = _ := by ring
      simp only [eval] at h ⊢
      rw [hterms] at h
      have : -evalTerms f (x.terms.map fun (i, a) => (i, a / g)) ≤ x.const / g := by
        rw [Int.le_ediv_iff_mul_le hg]
        linarith [mul_comm (evalTerms f (x.terms.map fun (i, a) => (i, a / g))) g]
      linarith
    · exact h

theorem evalTerms_filter (as : List (Nat × Int)) :
    evalTerms f (as.filter (·.2 ≠ 0)) = evalTerms f as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.filter_cons]
    split
    · simp only [evalTerms, ih]
    · next h =>
      have h0 : a.2 = 0 := by simpa using h
      rw [ih, evalTerms, h0, Int.zero_mul, Int.zero_add]

/-- Reducing the coefficients changes nothing modulo `2 ^ w`. -/
theorem eval_wrap (w : Nat) (x : Linear) :
    (x.wrap w).eval f ≡ x.eval f [ZMOD (2 ^ w : Nat)] := by
  have small (l h a : Int) :
      (if l ≤ a ∧ a < h then a else (a + h) % ((2 ^ w : Nat) : Int) - h) ≡ a [ZMOD (2 ^ w : Nat)] := by
    split
    · exact .rfl
    · have := (Int.mod_modEq (a + h) (2 ^ w : Nat)).sub_right h
      rwa [Int.add_sub_cancel] at this
  unfold wrap eval
  dsimp only
  rw [evalTerms_filter]
  refine (small _ _ _).add ?_
  generalize x.terms = as
  induction as with
  | nil => exact .rfl
  | cons a as ih =>
    simp only [List.map_cons, evalTerms]
    exact ((small _ _ _).mul_right _).add ih

theorem eval_of_isEmpty {x : Linear} (h : x.terms.isEmpty = true) : x.eval f = x.const := by
  simp [eval, List.isEmpty_iff.1 h, evalTerms]

theorem eval_orTerm {i : Nat} {x : Linear} (h : x.eval f = f i) : (x.orTerm i).eval f = f i := by
  unfold orTerm
  split
  · exact eval_term f i
  · exact h

end Linear

/-! ## Nodes -/

variable {v : Nat → SmtValue}

theorem numOf_eq {i : Nat} {n : Int} (h : num? (v i) = some n) : numOf v i = n := by
  simp [numOf, h]

theorem numOf_numeral {i : Nat} {n : Int} (h : v i = .Numeral n) : numOf v i = n := by
  simp [numOf, h]

theorem spec_int {k : Int} {us : List SmtValue} {w : SmtValue} (h : Op.Spec (.int k) us w) :
    w = .Numeral k := by cases h; rfl

theorem spec_add {us : List SmtValue} {w : SmtValue} (h : Op.Spec .add us w) :
    ∃ x y : Int, us = [.Numeral x, .Numeral y] ∧ w = .Numeral (x + y) := by cases h; exact ⟨_, _, rfl, rfl⟩

theorem spec_le {us : List SmtValue} {w : SmtValue} (h : Op.Spec .le us w) :
    ∃ x y : Int, us = [.Numeral x, .Numeral y] ∧ w = .Boolean (decide (x ≤ y)) := by
  cases h; exact ⟨_, _, rfl, rfl⟩

theorem spec_ite {us : List SmtValue} {w : SmtValue} (h : Op.Spec .ite us w) :
    ∃ (c : Bool) (x y : _), us = [.Boolean c, x, y] ∧ w = if c then x else y := by
  cases h; exact ⟨_, _, _, rfl, rfl⟩

theorem numOf_word {i w x : Nat} (h : v i = wordValue w x) (hx : x < 2 ^ w) :
    numOf v i = x := numOf_eq (h ▸ num?_wordValue hx)

theorem wordValue_inj {w x w' x' : Nat} (h : wordValue w x = wordValue w' x') :
    w = w' ∧ x = x' := by
  simpa using h

theorem spec_word {w n : Nat} {us : List SmtValue} {r : SmtValue} (h : Op.Spec (.word w n) us r) :
    r = wordValue w n ∧ n < 2 ^ w := by cases h with | word h => exact ⟨rfl, h⟩

theorem spec_wordNot {w : Nat} {us : List SmtValue} {r : SmtValue}
    (h : Op.Spec (.wordUnary .not w) us r) :
    ∃ x, x < 2 ^ w ∧ us = [wordValue w x] ∧ r = wordValue w (2 ^ w - 1 - x) := by
  cases h with | wordUnary hx =>
  refine ⟨_, hx, rfl, ?_⟩
  rw [WordUnary.apply, Nat.mod_eq_of_lt (by omega)]

theorem spec_zeroExtend {k : Nat} {us : List SmtValue} {r : SmtValue}
    (h : Op.Spec (.zeroExtend k) us r) :
    ∃ w x, x < 2 ^ w ∧ x < 2 ^ (k + w) ∧ us = [wordValue w x] ∧ r = wordValue (k + w) x := by
  cases h with | @zeroExtend w _ x hx =>
  have hx' : x < 2 ^ (k + w) := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨_, _, hx, hx', rfl, by rw [Nat.mod_eq_of_lt hx']⟩

theorem spec_wordToInt {us : List SmtValue} {r : SmtValue} (h : Op.Spec .wordToInt us r) :
    ∃ w x : Nat, x < 2 ^ w ∧ us = [wordValue w x] ∧ r = .Numeral x := by
  cases h with | wordToInt hx => exact ⟨_, _, hx, rfl, rfl⟩

theorem spec_concat {w : Nat} {us : List SmtValue} {r : SmtValue} (h : Op.Spec (.concat w) us r) :
    ∃ u x y, x < 2 ^ u ∧ y < 2 ^ w ∧ x * 2 ^ w + y < 2 ^ (u + w) ∧
      us = [wordValue u x, wordValue w y] ∧ r = wordValue (u + w) (x * 2 ^ w + y) := by
  cases h with | @concat u _ x y hx hy =>
  have hlt : x * 2 ^ w + y < 2 ^ (u + w) := by
    have : (x + 1) * 2 ^ w ≤ 2 ^ u * 2 ^ w := Nat.mul_le_mul_right _ hx
    rw [Nat.pow_add]; rw [Nat.add_mul] at this; omega
  exact ⟨_, _, _, hx, hy, hlt, rfl, by rw [Nat.mod_eq_of_lt hlt]⟩

theorem spec_wordLt {us : List SmtValue} {r : SmtValue} (h : Op.Spec .wordLt us r) :
    ∃ w x y, x < 2 ^ w ∧ y < 2 ^ w ∧ us = [wordValue w x, wordValue w y] ∧
      r = .Boolean (decide (x < y)) := by
  cases h with | wordLt hx hy => exact ⟨_, _, _, hx, hy, rfl, rfl⟩

theorem spec_xor {w : Nat} {us : List SmtValue} {r : SmtValue}
    (h : Op.Spec (.wordBinary .xor w) us r) :
    ∃ x y, x < 2 ^ w ∧ y < 2 ^ w ∧ x ^^^ y < 2 ^ w ∧ us = [wordValue w x, wordValue w y] ∧
      r = wordValue w (x ^^^ y) := by
  cases h with | @wordBinary _ _ x y hx hy =>
  have h := Nat.xor_lt_two_pow hx hy
  exact ⟨x, y, hx, hy, h, rfl, congrArg _ (Nat.mod_eq_of_lt h)⟩

theorem spec_div {k : Int} {us : List SmtValue} {w : SmtValue} (h : Op.Spec (.div k) us w) :
    ∃ x : Int, k ≠ 0 ∧ us = [.Numeral x] ∧ w = .Numeral (x / k) := by
  cases h with | div hk => exact ⟨_, hk, rfl, rfl⟩

theorem spec_mod {k : Int} {us : List SmtValue} {w : SmtValue} (h : Op.Spec (.mod k) us w) :
    ∃ x : Int, k ≠ 0 ∧ us = [.Numeral x] ∧ w = .Numeral (x % k) := by
  cases h with | mod hk => exact ⟨_, hk, rfl, rfl⟩

theorem spec_quotient {us : List SmtValue} {w : SmtValue} (h : Op.Spec .quotient us w) :
    ∃ x y z : Int, us = [.Numeral x, .Numeral y] ∧ w = .Numeral z ∧ (y ≠ 0 → z = x / y) := by
  cases h with | quotient h => exact ⟨_, _, _, rfl, rfl, h⟩

theorem spec_remainder {us : List SmtValue} {w : SmtValue} (h : Op.Spec .remainder us w) :
    ∃ x y z : Int, us = [.Numeral x, .Numeral y] ∧ w = .Numeral z ∧ (y ≠ 0 → z = x % y) := by
  cases h with | remainder h => exact ⟨_, _, _, rfl, rfl, h⟩

/-! ### Bits that a bit-vector can have -/

/-- If the term is a bit-vector, then it has no other bits than `m`. -/
def Within (v : Nat → SmtValue) (i m : Nat) : Prop :=
  ∀ w n : Nat, v i = wordValue w n → n < 2 ^ w → ∀ k, n.testBit k = true → m.testBit k = true

theorem within_of {i w n m : Nat} (hi : v i = wordValue w n)
    (h : ∀ k, n.testBit k = true → m.testBit k = true) : Within v i m := by
  intro w' n' hi' _
  obtain ⟨rfl, rfl⟩ := wordValue_inj (hi.symm.trans hi')
  exact h

theorem le_of_testBit {n m : Nat} (h : ∀ k, n.testBit k = true → m.testBit k = true) : n ≤ m := by
  have : n &&& m = n := Nat.eq_of_testBit_eq fun k => by
    rw [Nat.testBit_and]
    cases hk : n.testBit k with
    | false => simp
    | true => simp [h k hk]
  exact this ▸ Nat.and_le_right

/-- Without a bit in common, numbers have the same sum as union. -/
theorem or_eq_add {x y : Nat} (h : x &&& y = 0) : x ||| y = x + y := by
  obtain ⟨w, hx, hy⟩ : ∃ w, x < 2 ^ w ∧ y < 2 ^ w :=
    ⟨x + y, Nat.lt_of_le_of_lt (Nat.le_add_right x y) Nat.lt_two_pow_self,
      Nat.lt_of_le_of_lt (Nat.le_add_left y x) Nat.lt_two_pow_self⟩
  have hw : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  have key := BitVec.add_eq_or_of_and_eq_zero (BitVec.ofNat (w + 1) x) (BitVec.ofNat (w + 1) y) (by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), h])
  have := congrArg BitVec.toNat key
  simp only [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (a := x) (by omega), Nat.mod_eq_of_lt (a := y) (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  exact this.symm

theorem and_eq_zero_of_masks {x y m n : Nat} (hx : ∀ k, x.testBit k = true → m.testBit k = true)
    (hy : ∀ k, y.testBit k = true → n.testBit k = true) (h : m &&& n = 0) : x &&& y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have := congrArg (Nat.testBit · k) h
  simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at this ⊢
  rcases this with h | h
  · left; cases hk : x.testBit k with
    | false => rfl
    | true => rw [hx k hk] at h; exact h
  · right; cases hk : y.testBit k with
    | false => rfl
    | true => rw [hy k hk] at h; exact h

theorem mask_node_sound {literal mask : Nat → Option Nat}
    (hliteral : ∀ a k, literal a = some k → ∃ w, k < 2 ^ w ∧ v a = wordValue w k)
    (hmask : ∀ a m, mask a = some m → Within v a m)
    {i : Nat} {n : Node} (h : n.op.Spec (n.args.map v) (v i)) {m : Nat}
    (hm : n.mask literal mask = some m) : Within v i m := by
  obtain ⟨op, args⟩ := n
  unfold Node.mask at hm
  dsimp only at h hm
  generalize hus : args.map v = us at h
  generalize hr : v i = r at h
  split at hm
  · cases hm
    exact within_of (hr.trans (spec_word h).1) fun _ hk => hk
  · obtain ⟨w, x, hx, _, rfl, rfl⟩ := spec_zeroExtend h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    exact within_of hr (hmask _ _ hm _ _ hus hx)
  · next w a b =>
    obtain ⟨u, x, y, hx, hy, -, rfl, rfl⟩ := spec_concat h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    obtain ⟨m, ha, rfl⟩ := Option.map_eq_some_iff.1 hm
    refine within_of hr fun k hk => ?_
    rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hy] at hk
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
    split at hk
    · right
      cases hb : mask b with
      | none => simpa [Nat.testBit_two_pow_sub_one]
      | some n => exact hmask _ _ hb _ _ hus.2 hy _ hk
    · left
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hmask _ _ ha _ _ hus.1 hx _ hk⟩
  · next w a b =>
    cases h with | @wordBinary _ _ x y hx hy =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    rw [WordBinary.apply, Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ hy)] at hr
    refine within_of hr fun k hk => ?_
    rw [Nat.testBit_and, Bool.and_eq_true] at hk
    split at hm
    · next ha hb =>
      cases hm
      rw [Nat.testBit_and, hmask _ _ ha _ _ hus.1 hx _ hk.1, hmask _ _ hb _ _ hus.2 hy _ hk.2]
      rfl
    · next ha hb => cases hm; exact hmask _ _ ha _ _ hus.1 hx _ hk.1
    · next ha hb => cases hm; exact hmask _ _ hb _ _ hus.2 hy _ hk.2
    · cases hm
  · next w a b =>
    cases h with | @wordBinary _ _ x y hx hy =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    rw [WordBinary.apply, Nat.mod_eq_of_lt (Nat.or_lt_two_pow hx hy)] at hr
    split at hm
    · next ha hb =>
      cases hm
      refine within_of hr fun k hk => ?_
      rw [Nat.testBit_or, Bool.or_eq_true] at hk ⊢
      exact hk.imp (hmask _ _ ha _ _ hus.1 hx _) (hmask _ _ hb _ _ hus.2 hy _)
    · cases hm
  · next w a b =>
    obtain ⟨x, y, hx, hy, -, rfl, rfl⟩ := spec_xor h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    split at hm
    · next ha hb =>
      cases hm
      refine within_of hr fun k hk => ?_
      rw [Nat.testBit_xor] at hk
      rw [Nat.testBit_or, Bool.or_eq_true]
      cases hxk : x.testBit k with
      | true => exact .inl (hmask _ _ ha _ _ hus.1 hx _ hxk)
      | false => exact .inr (hmask _ _ hb _ _ hus.2 hy _ (by simpa [hxk] using hk))
    · cases hm
  · next c a b =>
    obtain ⟨c, x, y, rfl, rfl⟩ := spec_ite h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    split at hm
    · next ha hb =>
      cases hm
      intro w n hn hlt k hk
      rw [Nat.testBit_or, Bool.or_eq_true]
      rw [hr] at hn
      cases c with
      | true => exact .inl (hmask _ _ ha _ _ (hus.2.1.trans hn) hlt _ hk)
      | false => exact .inr (hmask _ _ hb _ _ (hus.2.2.trans hn) hlt _ hk)
    · cases hm
  · next w a b =>
    cases h with | @wordBinary _ _ x y hx hy =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    split at hm
    · next ha hb =>
      split at hm
      · next hlt =>
        cases hm
        obtain ⟨u, -, hu⟩ := hliteral _ _ hb
        obtain ⟨-, rfl⟩ := wordValue_inj (hus.2.symm.trans hu)
        refine within_of hr fun k hk => ?_
        rw [WordBinary.apply, ite_eq_left hlt, ← Nat.shiftLeft_eq] at hk
        simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_eq_true] at hk ⊢
        exact ⟨hk.1, hk.2.1, hmask _ _ ha _ _ hus.1 hx _ hk.2.2⟩
      · cases hm
    · cases hm
  · next w a b =>
    cases h with | @wordBinary _ _ x y hx hy =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    split at hm
    · next ha hb =>
      split at hm
      · next hlt =>
        cases hm
        obtain ⟨u, -, hu⟩ := hliteral _ _ hb
        obtain ⟨-, rfl⟩ := wordValue_inj (hus.2.symm.trans hu)
        refine within_of hr fun k hk => ?_
        rw [WordBinary.apply, ite_eq_left hlt, ← Nat.shiftRight_eq_div_pow] at hk
        simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true] at hk ⊢
        exact hmask _ _ ha _ _ hus.1 hx _ hk.2
      · cases hm
    · cases hm
  · next a =>
    cases h with | @extract w _ _ x _ _ hx =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    obtain ⟨m, ha, rfl⟩ := Option.map_eq_some_iff.1 hm
    refine within_of hr fun k hk => ?_
    rw [← Nat.shiftRight_eq_div_pow] at hk
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true] at hk ⊢
    exact ⟨hk.1, hmask _ _ ha _ _ hus hx _ hk.2⟩
  · cases hm

theorem linear_node_sound {literal mask : Nat → Option Nat} {get : Nat → Linear}
    (hliteral : ∀ a k, literal a = some k → ∃ w, k < 2 ^ w ∧ v a = wordValue w k)
    (hmask : ∀ a m, mask a = some m → Within v a m)
    (hget : ∀ a, (get a).eval (numOf v) = numOf v a)
    {i : Nat} {n : Node} (h : n.op.Spec (n.args.map v) (v i)) :
    (n.linear literal mask get i).eval (numOf v) = numOf v i := by
  obtain ⟨op, args⟩ := n
  unfold Node.linear
  dsimp only at h ⊢
  split
  · next w a b =>
    split
    · next ha hb =>
      split
      · next hdisjoint =>
        refine Linear.eval_orTerm _ ?_
        generalize hus : [a, b].map v = us at h
        generalize hr : v i = r at h
        cases h with | @wordBinary _ _ x y hx hy =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
        have hlt := Nat.or_lt_two_pow hx hy
        rw [WordBinary.apply, Nat.mod_eq_of_lt hlt] at hr
        rw [Linear.eval_add, hget, hget, numOf_word hus.1 hx, numOf_word hus.2 hy,
          numOf_word hr hlt, or_eq_add (and_eq_zero_of_masks (hmask _ _ ha _ _ hus.1 hx)
            (hmask _ _ hb _ _ hus.2 hy) hdisjoint), Nat.cast_add]
      · simp
    · simp
  · next w a b =>
    split
    · next ha hb =>
      split
      · next hdisjoint =>
        refine Linear.eval_orTerm _ ?_
        obtain ⟨x, y, hx, hy, hlt, hus, hr⟩ := spec_xor h
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
        have hzero := and_eq_zero_of_masks (hmask _ _ ha _ _ hus.1 hx) (hmask _ _ hb _ _ hus.2 hy)
          hdisjoint
        have hor : x ^^^ y = x ||| y := Nat.eq_of_testBit_eq fun k => by
          have := congrArg (Nat.testBit · k) hzero
          simp only [Nat.testBit_and, Nat.zero_testBit] at this
          rw [Nat.testBit_xor, Nat.testBit_or]
          cases h1 : x.testBit k <;> cases h2 : y.testBit k <;> simp_all
        rw [Linear.eval_add, hget, hget, numOf_word hus.1 hx, numOf_word hus.2 hy,
          numOf_word hr hlt, hor, or_eq_add hzero, Nat.cast_add]
      · simp
    · simp
  · next w a b =>
    split
    · next ha hb =>
      split
      · next hsmall =>
        refine Linear.eval_orTerm _ ?_
        generalize hus : [a, b].map v = us at h
        generalize hr : v i = r at h
        cases h with | @wordBinary _ _ x y hx hy =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
        have hlt : x + y < 2 ^ w := by
          have := le_of_testBit (hmask _ _ ha _ _ hus.1 hx)
          have := le_of_testBit (hmask _ _ hb _ _ hus.2 hy)
          omega
        rw [WordBinary.apply, Nat.mod_eq_of_lt hlt] at hr
        rw [Linear.eval_add, hget, hget, numOf_word hus.1 hx, numOf_word hus.2 hy,
          numOf_word hr hlt, Nat.cast_add]
      · simp
    · simp
  · next w a b =>
    split
    · next m k ha hb =>
      split
      · next hk =>
        split
        · next hsmall =>
          generalize hus : [a, b].map v = us at h
          generalize hr : v i = r at h
          cases h with | @wordBinary _ _ x y hx hy =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
          obtain ⟨u, -, hu⟩ := hliteral _ _ hb
          obtain ⟨-, rfl⟩ := wordValue_inj (hus.2.symm.trans hu)
          have hlt : x * 2 ^ y < 2 ^ w := Nat.lt_of_le_of_lt
            (Nat.mul_le_mul_right _ (le_of_testBit (hmask _ _ ha _ _ hus.1 hx))) hsmall
          rw [WordBinary.apply, ite_eq_left hk, Nat.mod_eq_of_lt hlt] at hr
          rw [Linear.eval_scale, hget, numOf_word hus.1 hx, numOf_word hr hlt, Nat.cast_mul,
            mul_comm]
        · simp
      · simp
    · simp
  · simp [numOf_numeral (spec_int h)]
  · obtain ⟨x, y, hargs, hi⟩ := spec_add h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    refine Linear.eval_orTerm _ ?_
    simp [hget, numOf_numeral hargs.1, numOf_numeral hargs.2, numOf_numeral hi]
  · next a b =>
    obtain ⟨x, y, hargs, hi⟩ := spec_mul h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    have ha := (hget a).trans (numOf_numeral hargs.1)
    have hb := (hget b).trans (numOf_numeral hargs.2)
    split
    · next hx =>
      have : (get a).const = x := by
        rw [← ha]; simp [Linear.eval, List.isEmpty_iff.1 hx, Linear.evalTerms]
      simp [this, hb, numOf_numeral hi]
    · split
      · next hy =>
        have : (get b).const = y := by
          rw [← hb]; simp [Linear.eval, List.isEmpty_iff.1 hy, Linear.evalTerms]
        simp [this, ha, numOf_numeral hi, mul_comm]
      · simp
  · obtain ⟨hi, hk⟩ := spec_word h
    simp [numOf_word hi hk]
  · obtain ⟨x, hx, hargs, hi⟩ := spec_wordNot h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    rw [Linear.eval_sub, Linear.eval_const, hget, numOf_word hargs hx, numOf_word hi (by omega)]
    omega
  · obtain ⟨w, x, hx, hx', hargs, hi⟩ := spec_zeroExtend h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    rw [hget, numOf_word hargs hx, numOf_word hi hx']
  · obtain ⟨w, x, hx, hargs, hi⟩ := spec_wordToInt h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    rw [hget, numOf_word hargs hx, numOf_numeral hi]
  · obtain ⟨u, x, y, hx, hy, hlt, hargs, hi⟩ := spec_concat h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    refine Linear.eval_orTerm _ ?_
    rw [Linear.eval_add, Linear.eval_scale, hget, hget, numOf_word hargs.1 hx,
      numOf_word hargs.2 hy, numOf_word hi hlt]
    push_cast
    ring
  · simp

/-! ### Modulo `2 ^ w` -/

/-- If the term is a bit-vector of width `w`, then the expression equals it modulo
`2 ^ w`. -/
def IsSum (v : Nat → SmtValue) (i : Nat) (x : Linear) : Prop :=
  ∀ w n : Nat, v i = wordValue w n → n < 2 ^ w → x.eval (numOf v) ≡ n [ZMOD (2 ^ w : Nat)]

theorem isSum_of {i w n : Nat} {x : Linear} (hi : v i = wordValue w n)
    (h : x.eval (numOf v) ≡ n [ZMOD (2 ^ w : Nat)]) : IsSum v i x := by
  intro w' n' hi' _
  obtain ⟨rfl, rfl⟩ := wordValue_inj (hi.symm.trans hi')
  exact h

theorem isSum_exact {i : Nat} {x : Linear} (h : x.eval (numOf v) = numOf v i) : IsSum v i x := by
  intro w n hi hn
  rw [h, numOf_word hi hn]

theorem isSum_orTerm {i : Nat} {x : Linear} (h : IsSum v i x) : IsSum v i (x.orTerm i) := by
  unfold Linear.orTerm
  split
  · exact isSum_exact (Linear.eval_term _ i)
  · exact h

theorem natMod_modEq (n w : Nat) : ((n % 2 ^ w : Nat) : Int) ≡ n [ZMOD (2 ^ w : Nat)] := by
  rw [Int.natCast_mod]
  exact Int.mod_modEq _ _

theorem sum_node_sound {exact get : Nat → Linear}
    (hexact : ∀ a, (exact a).eval (numOf v) = numOf v a) (hget : ∀ a, IsSum v a (get a))
    {i : Nat} {n : Node} (h : n.op.Spec (n.args.map v) (v i)) : IsSum v i (n.sum exact get i) := by
  obtain ⟨op, args⟩ := n
  unfold Node.sum
  dsimp only at h ⊢
  generalize hus : args.map v = us at h
  generalize hr : v i = r at h
  split
  · obtain ⟨x, hx, rfl, rfl⟩ := spec_wordNot h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    refine isSum_of hr ((Linear.eval_wrap ..).trans ?_)
    rw [Linear.eval_sub, Linear.eval_const]
    refine ((hget _ _ _ hus hx).sub_left (-1)).trans ?_
    refine (Int.modEq_iff_dvd.2 ⟨1, ?_⟩)
    omega
  · cases h with | @wordUnary _ w x hx =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    refine isSum_of hr ((Linear.eval_wrap ..).trans ?_)
    rw [Linear.eval_scale]
    refine ((hget _ _ _ hus hx).mul_left (-1)).trans (.trans ?_ (natMod_modEq _ _).symm)
    refine (Int.modEq_iff_dvd.2 ⟨1, ?_⟩)
    rw [WordUnary.apply]
    omega
  · cases h with | @wordBinary _ w x y hx hy =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    refine isSum_orTerm (isSum_of hr ((Linear.eval_wrap ..).trans ?_))
    rw [Linear.eval_add]
    refine ((hget _ _ _ hus.1 hx).add (hget _ _ _ hus.2 hy)).trans
      (.trans ?_ (natMod_modEq _ _).symm)
    rw [WordBinary.apply, Nat.cast_add]
  · next a b =>
    cases h with | @wordBinary _ w x y hx hy =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    have ha := hget _ _ _ hus.1 hx
    have hb := hget _ _ _ hus.2 hy
    split
    · next h0 =>
      rw [Linear.eval_of_isEmpty _ h0] at ha
      refine isSum_of hr ((Linear.eval_wrap ..).trans ?_)
      rw [Linear.eval_scale]
      refine (ha.mul hb).trans (.trans ?_ (natMod_modEq _ _).symm)
      rw [WordBinary.apply, Nat.cast_mul]
    · split
      · next h0 =>
        rw [Linear.eval_of_isEmpty _ h0] at hb
        refine isSum_of hr ((Linear.eval_wrap ..).trans ?_)
        rw [Linear.eval_scale]
        refine (hb.mul ha).trans (.trans ?_ (natMod_modEq _ _).symm)
        rw [WordBinary.apply, Nat.cast_mul, mul_comm]
      · exact isSum_exact (Linear.eval_term _ i)
  · next a b =>
    cases h with | @wordBinary _ w x y hx hy =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    have ha := hget _ _ _ hus.1 hx
    have hb := (hexact b).trans (numOf_word hus.2 hy)
    split
    · exact isSum_exact (Linear.eval_term _ i)
    · next h0 =>
      rw [Linear.eval_of_isEmpty _ (by simpa using h0)] at hb
      rw [hb]
      split
      · next hy' =>
        refine isSum_of hr ((Linear.eval_wrap ..).trans ?_)
        rw [Linear.eval_scale]
        refine (ha.mul_left _).trans (.trans ?_ (natMod_modEq _ _).symm)
        rw [WordBinary.apply, ite_eq_left (Int.ofNat_lt.1 hy'), Int.toNat_natCast, Nat.cast_mul,
          mul_comm]
      · next hy' =>
        refine isSum_of hr ?_
        rw [WordBinary.apply, ite_eq_right (fun h => hy' (Int.ofNat_lt.2 h))]
        simp [Linear.eval, Linear.evalTerms]
  · next w _ _ =>
    obtain ⟨u, x, y, hx, hy, hlt, rfl, rfl⟩ := spec_concat h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    refine isSum_orTerm (isSum_of hr ?_)
    rw [Linear.eval_add, Linear.eval_scale, hexact, numOf_word hus.2 hy, Nat.cast_add]
    refine Int.ModEq.add_right _ ?_
    have := (hget _ _ _ hus.1 hx).mul_left' (c := ((2 ^ w : Nat) : Int))
    rwa [← Nat.cast_mul, ← Nat.pow_add, Nat.add_comm w u, ← Nat.cast_mul,
      Nat.mul_comm _ x] at this
  · cases h with | @extract w h _ x hl hh hx =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    refine isSum_of hr ((Linear.eval_wrap ..).trans (.trans ?_ (natMod_modEq _ _).symm))
    refine .trans ((hget _ _ _ hus hx).of_dvd ?_) (by simp)
    exact_mod_cast Nat.pow_dvd_pow 2 (by omega)
  · next w _ =>
    cases h with | @intToWord _ x =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    refine isSum_of hr ((Linear.eval_wrap ..).trans ?_)
    rw [hexact, numOf_numeral hus, Int.toNat_of_nonneg
      (Int.emod_nonneg _ (two_pow_pos' w).ne')]
    exact (Int.mod_modEq _ _).symm
  · exact isSum_exact (hexact i)

section

variable {p : Problem}
  (hp : ∀ i (hi : i < p.nodes.size), p.nodes[i].op.Spec (p.nodes[i].args.map v) (v i))
include hp

theorem literal_sound (a k : Nat) (h : Node.word? p.nodes[a]? = some k) :
    ∃ w, k < 2 ^ w ∧ v a = wordValue w k := by
  unfold Node.word? at h
  split at h
  · next w k' ha =>
    cases h
    obtain ⟨hi, ha⟩ := Array.getElem?_eq_some_iff.1 ha
    have := hp a hi
    rw [ha] at this
    obtain ⟨h, hlt⟩ := spec_word this
    exact ⟨w, hlt, h⟩
  · cases h

theorem masks_sound (i m : Nat) (h : p.masks.getD i none = some m) : Within v i m := by
  have key : ∀ (n : Nat) (hn : n ≤ p.nodes.size),
      (∀ i m : Nat, (Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array (Option Nat)))
        fun i h done => done.push ((p.nodes[i]'(by omega)).mask (fun a => Node.word? p.nodes[a]?)
          (done.getD · none))).getD i none = some m → Within v i m) ∧
      (Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array (Option Nat)))
        fun i h done => done.push ((p.nodes[i]'(by omega)).mask (fun a => Node.word? p.nodes[a]?)
          (done.getD · none))).size = n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨hget, hsize⟩ := ih (by omega)
      rw [Nat.fold_succ]
      refine ⟨fun i m h => ?_, by rw [Array.size_push, hsize]⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push] at h
      split at h
      · next hi =>
        rw [hsize] at hi
        subst hi
        exact mask_node_sound (literal_sound hp) hget (hp i (by omega)) h
      · rw [← Array.getD_eq_getD_getElem?] at h; exact hget i m h
  exact (key p.nodes.size le_rfl).1 i m h

theorem linears_sound (i : Nat) :
    (p.linears.getD i (.term i)).eval (numOf v) = numOf v i := by
  have key : ∀ (n : Nat) (hn : n ≤ p.nodes.size) (i : Nat),
      ((Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array Linear)) fun i h done =>
        done.push ((p.nodes[i]'(by omega)).linear (fun a => Node.word? p.nodes[a]?)
          (p.masks.getD · none) (fun a => done.getD a (.term a)) i)).getD i
          (.term i)).eval (numOf v) = numOf v i ∧
      (Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array Linear)) fun i h done =>
        done.push ((p.nodes[i]'(by omega)).linear (fun a => Node.word? p.nodes[a]?)
          (p.masks.getD · none) (fun a => done.getD a (.term a)) i)).size = n := by
    intro n
    induction n with
    | zero => intro _ i; simp
    | succ n ih =>
      intro hn i
      have hsize := (ih (by omega) i).2
      have hget := fun a => (ih (by omega) a).1
      rw [Nat.fold_succ]
      refine ⟨?_, by rw [Array.size_push, hsize]⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
      split
      · next hi =>
        rw [hsize] at hi
        subst hi
        exact linear_node_sound (literal_sound hp) (masks_sound hp) hget (hp i (by omega))
      · rw [← Array.getD_eq_getD_getElem?]; exact hget i
  exact (key p.nodes.size le_rfl i).1

theorem sums_sound (i : Nat) : IsSum v i ((p.sums p.linears).getD i (.term i)) := by
  have hexact := linears_sound hp
  have key : ∀ (n : Nat) (hn : n ≤ p.nodes.size) (d : Nat → Linear), (∀ i, IsSum v i (d i)) →
      ∀ (i : Nat),
      IsSum v i ((Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array Linear)) fun i h done =>
        done.push ((p.nodes[i]'(by omega)).sum (fun a => p.linears.getD a (.term a))
          (fun a => done.getD a (p.linears.getD a (.term a))) i)).getD i (d i)) ∧
      (Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array Linear)) fun i h done =>
        done.push ((p.nodes[i]'(by omega)).sum (fun a => p.linears.getD a (.term a))
          (fun a => done.getD a (p.linears.getD a (.term a))) i)).size = n := by
    intro n
    induction n with
    | zero => intro _ d hd i; simpa using hd i
    | succ n ih =>
      intro hn d hd i
      have hsize := (ih (by omega) d hd i).2
      rw [Nat.fold_succ]
      refine ⟨?_, by rw [Array.size_push, hsize]⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
      split
      · next hi =>
        rw [hsize] at hi
        subst hi
        exact sum_node_sound hexact
          (fun a => (ih (by omega) _ (fun i => isSum_exact (hexact i)) a).1) (hp i (by omega))
      · rw [← Array.getD_eq_getD_getElem?]; exact (ih (by omega) d hd i).1
  exact (key p.nodes.size le_rfl _ (fun i => isSum_exact (Linear.eval_term _ i)) i).1

omit hp in
theorem compare_sound {f : Nat → Int} {upper : Bool} {x y : Linear} (h : x.eval f = y.eval f) :
    0 ≤ (Linear.compare upper x y).eval f := by
  unfold Linear.compare
  split <;> rw [Linear.eval_sub, h] <;> omega

omit hp in
theorem numOf_mem {get : Nat → Dom} (hv : ∀ i, v i ∈ get i) {i : Nat}
    (h : (get i).itv ≠ .top) : numOf v i ∈ (get i).itv := by
  have hvi := hv i
  cases hd : get i with
  | num I =>
    rw [hd] at hvi
    obtain ⟨n, hn, hI, _⟩ := Dom.mem_num.1 hvi
    exact numOf_eq hn ▸ hI
  | _ => simp [hd, Dom.itv] at h

/-- What is known of a node that combines two bit-vectors. -/
theorem word_node {i a b w : Nat} {f : WordBinary}
    (h : p.nodes[i]? = some ⟨.wordBinary f w, [a, b]⟩) :
    ∃ x y, x < 2 ^ w ∧ y < 2 ^ w ∧ v a = wordValue w x ∧ v b = wordValue w y ∧
      v i = wordValue w (f.apply w x y % 2 ^ w) := by
  obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 h
  have hspec := hp _ hi
  rw [hn] at hspec
  dsimp only at hspec
  generalize hr : v i = r at hspec
  generalize hus : [a, b].map v = us at hspec
  cases hspec with | wordBinary hx hy =>
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
  exact ⟨_, _, hx, hy, hus.1, hus.2, rfl⟩

/-- What is known of a product. -/
theorem mul_node {i a b : Nat} (h : p.nodes[i]? = some ⟨.mul, [a, b]⟩) :
    ∃ x y : Int, v a = .Numeral x ∧ v b = .Numeral y ∧ v i = .Numeral (x * y) := by
  obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 h
  have hspec := hp _ hi
  rw [hn] at hspec
  obtain ⟨x, y, hargs, hr⟩ := spec_mul hspec
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
  exact ⟨x, y, hargs.1, hargs.2, hr⟩

omit hp in
theorem Itv.of_within {I : Itv} {n k : Int} (hn : n ∈ I) {upper : Bool}
    (h : I.within k upper = true) : if upper then n ≤ k else k ≤ n := by
  unfold Itv.within at h
  cases upper
  · simp only [Bool.false_eq_true, ite_false, Option.any_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨l, hl, h⟩ := h
    exact h.trans (hn.1 l hl)
  · simp only [ite_true, Option.any_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨u, hu, h⟩ := h
    exact (hn.2 u hu).trans h

theorem simpleInequality_sound {get : Nat → Dom} (hv : ∀ i, v i ∈ get i)
    {sorts : Array (Option Srt)} (hlinks : ∀ ls, (links p sorts get ls).Sound v) {s : Source}
    {x : Linear} (h : simpleInequality p sorts p.linears get s = some x) :
    0 ≤ x.eval (numOf v) := by
  have hl := linears_sound hp
  -- What the domain of a Boolean says about its value.
  have hbool : ∀ {i : Nat} {b : Bool}, v i = .Boolean b →
      ((get i).itv.isTrue = true → b = true) ∧ ((get i).itv.isFalse = true → b = false) := by
    intro i b hi
    have hmem := Dom.mem_itv (num?_boolean _) (hi ▸ hv i)
    constructor <;> intro h
    · have := Itv.one_le_of_isTrue hmem h
      cases b <;> simp_all
    · have := Itv.le_zero_of_isFalse hmem h
      cases b <;> simp_all
  unfold simpleInequality at h
  dsimp only at h
  split at h
  · split at h
    · next a b hn =>
      obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
      have hspec := hp _ hi
      rw [hn] at hspec
      obtain ⟨x, y, hargs, hr⟩ := spec_le hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      split at h
      · next ht =>
        have hxy : x ≤ y := of_decide_eq_true ((hbool hr).1 ht)
        cases h
        simp only [Linear.eval_sub, hl, numOf_numeral hargs.1, numOf_numeral hargs.2]; omega
      · split at h
        · next hf =>
          have hxy : ¬ x ≤ y := of_decide_eq_false ((hbool hr).2 hf)
          cases h
          simp only [Linear.eval_sub, Linear.eval_add, Linear.eval_const, hl,
            numOf_numeral hargs.1, numOf_numeral hargs.2]
          omega
        · cases h
    · next a b hn =>
      obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
      have hspec := hp _ hi
      rw [hn] at hspec
      obtain ⟨w, x, y, hx, hy, hargs, hr⟩ := spec_wordLt hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      split at h
      · next ht =>
        have hxy : x < y := of_decide_eq_true ((hbool hr).1 ht)
        cases h
        simp only [Linear.eval_sub, Linear.eval_add, Linear.eval_const, hl,
          numOf_word hargs.1 hx, numOf_word hargs.2 hy]
        omega
      · split at h
        · next hf =>
          have hxy : ¬ x < y := of_decide_eq_false ((hbool hr).2 hf)
          cases h
          simp only [Linear.eval_sub, hl, numOf_word hargs.1 hx, numOf_word hargs.2 hy]
          omega
        · cases h
    · next a b hn =>
      obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
      have hspec := hp _ hi
      rw [hn] at hspec
      obtain ⟨u, w, c, hargs, hr, hc⟩ := spec_eq hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      split at h
      · next ht =>
        have hab : v a = v b := by rw [hargs.1, hargs.2, hc.1 ((hbool hr).1 ht)]
        cases h
        exact compare_sound (by rw [hl, hl, numOf, hab, numOf])
      · cases h
    · next c a b hn =>
      obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
      have hspec := hp _ hi
      rw [hn] at hspec
      obtain ⟨t, u, w, hargs, hr⟩ := spec_ite hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      split at h
      · next ht =>
        rw [(hbool hargs.1).1 ht, ite_eq_left rfl, ← hargs.2.1] at hr
        cases h
        exact compare_sound (by rw [hl, hl, numOf, hr, numOf])
      · split at h
        · next hf =>
          rw [(hbool hargs.1).2 hf, ite_eq_right Bool.false_ne_true, ← hargs.2.2] at hr
          cases h
          exact compare_sound (by rw [hl, hl, numOf, hr, numOf])
        · cases h
    · next a b hn =>
      obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
      have hspec := hp _ hi
      rw [hn] at hspec
      obtain ⟨x, y, hargs, hr⟩ := spec_add hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      cases h
      exact compare_sound (by rw [Linear.eval_add, hl, hl, hl, numOf_numeral hargs.1,
        numOf_numeral hargs.2, numOf_numeral hr])
    · next k a hn =>
      obtain ⟨hi, hn⟩ := Array.getElem?_eq_some_iff.1 hn
      have hspec := hp _ hi
      rw [hn] at hspec
      obtain ⟨x, hk, hargs, hr⟩ := spec_div hspec
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      have h1 := Int.emod_nonneg x hk
      have h2 := Int.emod_lt_abs x hk
      have h3 := Int.emod_add_mul_ediv x k
      rw [Int.abs_eq_natAbs] at h2
      cases h
      split <;> simp only [Linear.eval_sub, Linear.eval_scale, Linear.eval_const, hl,
        numOf_numeral hargs, numOf_numeral hr] <;> omega
    · next w a b hn =>
      obtain ⟨x, y, hx, hy, ha, hb, hr⟩ := word_node hp hn
      rw [WordBinary.apply, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)] at hr
      have h1 : x &&& y ≤ x := Nat.and_le_left
      have h2 : x &&& y ≤ y := Nat.and_le_right
      cases h
      split <;> simp only [Linear.eval_sub, hl, numOf_word ha hx, numOf_word hb hy,
        numOf_word hr (Nat.lt_of_le_of_lt h1 hx)] <;> omega
    · next w a b hn =>
      obtain ⟨x, y, hx, hy, ha, hb, hr⟩ := word_node hp hn
      have hlt := Nat.or_lt_two_pow hx hy
      rw [WordBinary.apply, Nat.mod_eq_of_lt hlt] at hr
      have h1 : x ≤ x ||| y := Nat.left_le_or
      have h2 : y ≤ x ||| y := Nat.right_le_or
      cases h
      split <;> simp only [Linear.eval_sub, hl, numOf_word ha hx, numOf_word hb hy,
        numOf_word hr hlt] <;> omega
    · next w a b hn =>
      split at h
      · obtain ⟨x, y, hx, hy, ha, hb, hr⟩ := word_node hp hn
        have h1 : x % y ≤ x := Nat.mod_le x y
        rw [WordBinary.apply, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 hx)] at hr
        cases h
        simp only [Linear.eval_sub, hl, numOf_word ha hx,
          numOf_word hr (Nat.lt_of_le_of_lt h1 hx)]
        omega
      · cases h
    · next w a b hn =>
      split at h
      · obtain ⟨x, y, hx, hy, ha, hb, hr⟩ := word_node hp hn
        have h1 : WordBinary.lshr.apply w x y ≤ x := by
          rw [WordBinary.apply]
          split
          · exact Nat.div_le_self ..
          · exact Nat.zero_le _
        rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 hx)] at hr
        cases h
        simp only [Linear.eval_sub, hl, numOf_word ha hx,
          numOf_word hr (Nat.lt_of_le_of_lt h1 hx)]
        omega
      · cases h
    · cases h
  · next i k upper =>
    split at h
    · next hk =>
      have := Itv.of_within (numOf_mem hv (i := i) (by
        intro ht; rw [ht] at hk; cases upper <;> cases hk)) hk
      cases h
      cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] at this <;>
        simp only [Linear.compare, Bool.false_eq_true, ite_false, ite_true, Linear.eval_sub,
          Linear.eval_const, hl] <;> omega
    · cases h
  · next i k m upper₁ upper₂ =>
    split at h
    · next a b hn =>
      split at h
      · next hb =>
        obtain ⟨x, y, ha, hb', hr⟩ := mul_node hp hn
        rw [Bool.and_eq_true] at hb
        have hx := Itv.of_within (Dom.mem_itv (num?_numeral x) (ha ▸ hv a)) hb.1
        have hy := Itv.of_within (Dom.mem_itv (num?_numeral y) (hb' ▸ hv b)) hb.2
        cases h
        unfold Linear.compare
        split <;> simp only [Linear.eval_sub, Linear.eval_add, Linear.eval_scale,
          Linear.eval_const, hl, numOf_numeral ha, numOf_numeral hb', numOf_numeral hr]
        all_goals cases upper₁ <;> cases upper₂ <;> simp_all <;> nlinarith
      · cases h
    · cases h
  · next i k first upper =>
    split at h
    · next a b hn =>
      obtain ⟨x, y, ha, hb', hr⟩ := mul_node hp hn
      cases first <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> split at h
      · next hb =>
        rw [Bool.and_eq_true] at hb
        cases h
        refine compare_sound ?_
        have hy := Dom.mem_itv (num?_numeral y) (hb' ▸ hv b)
        have h1 : y ≤ k := Itv.of_within hy hb.1
        have h2 : k ≤ y := Itv.of_within hy hb.2
        rw [hl, Linear.eval_scale, hl, numOf_numeral hr, numOf_numeral ha,
          show y = k by omega, mul_comm]
      · cases h
      · next hb =>
        rw [Bool.and_eq_true] at hb
        cases h
        refine compare_sound ?_
        have hx := Dom.mem_itv (num?_numeral x) (ha ▸ hv a)
        have h1 : x ≤ k := Itv.of_within hx hb.1
        have h2 : k ≤ x := Itv.of_within hx hb.2
        rw [hl, Linear.eval_scale, hl, numOf_numeral hr, numOf_numeral hb',
          show x = k by omega]
      · cases h
    · cases h
  · next i k =>
    split at h
    · next a b hn =>
      obtain ⟨x, y, ha, hb', hr⟩ := mul_node hp hn
      split at h
      · next hab =>
        have hxy : x = y := by
          rw [← numOf_numeral ha, ← numOf_numeral hb', ← hl a, ← hl b, hab]
        subst hxy
        cases h
        simp only [Linear.eval_sub, Linear.eval_add, Linear.eval_scale, Linear.eval_const, hl,
          numOf_numeral ha, numOf_numeral hr]
        rcases lt_or_ge k x with h | h <;> nlinarith
      · cases h
    · cases h
  · next ls a b =>
    split at h
    · next hab =>
      have := (hlinks ls).same hab
      cases h
      simp only [Linear.eval_sub, hl, numOf, this, sub_self, le_refl]
    · cases h
  · cases h
    simp [Linear.eval, Linear.evalTerms]
  · cases h
  · cases h

omit hp in
/-- The product of two expressions has the product of their values. -/
theorem eval_times {f : Nat → Int} {name : Nat → Nat → Option Nat}
    (hname : ∀ i j n, name i j = some n → f n = f i * f j) {x y z : Linear}
    (h : x.times name y = some z) : z.eval f = x.eval f * y.eval f := by
  have row : ∀ (i : Nat) (ys : List (Nat × Int)) (r : Linear),
      (ys.foldr (init := some ((Linear.term i).scale y.const)) fun (j, b) row => do
        return (← row).add ((Linear.term (← name i j)).scale b)) = some r →
      r.eval f = f i * (y.const + Linear.evalTerms f ys) := by
    intro i ys
    induction ys with
    | nil => intro r h; cases h; simp [Linear.evalTerms, mul_comm]
    | cons t ys ih =>
      intro r h
      simp only [List.foldr_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨s, hs, n, hn, rfl⟩ := h
      rw [Linear.eval_add, Linear.eval_scale, Linear.eval_term, ih s hs, hname i _ n hn]
      simp only [Linear.evalTerms]
      ring
  have rows : ∀ (xs : List (Nat × Int)) (r : Linear),
      (xs.foldr (init := some (y.scale x.const)) fun (i, a) sum => do
        let row ← y.terms.foldr (init := some ((Linear.term i).scale y.const)) fun (j, b) row => do
          return (← row).add ((Linear.term (← name i j)).scale b)
        return (← sum).add (row.scale a)) = some r →
      r.eval f = (x.const + Linear.evalTerms f xs) * y.eval f := by
    intro xs
    induction xs with
    | nil => intro r h; cases h; simp [Linear.evalTerms]
    | cons t xs ih =>
      intro r h
      simp only [List.foldr_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨q, hq, s, hs, rfl⟩ := h
      have hq := row t.1 y.terms q (by simpa using hq)
      have hs := ih s (by simpa using hs)
      rw [Linear.eval_add, Linear.eval_scale, hs, hq]
      simp only [Linear.evalTerms, Linear.eval]
      ring
  exact rows x.terms z h

theorem productOf_sound {nodes : List Nat} {i j n : Nat}
    (h : productOf p p.linears nodes i j = some n) : numOf v n = numOf v i * numOf v j := by
  have h := List.find?_some h
  split at h
  · next a b hn =>
    obtain ⟨x, y, ha, hb, hr⟩ := mul_node hp hn
    have hla := linears_sound hp a
    have hlb := linears_sound hp b
    rw [numOf_numeral ha] at hla
    rw [numOf_numeral hb] at hlb
    rw [numOf_numeral hr]
    rcases of_decide_eq_true h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, Linear.eval_term] at hla <;> rw [h2, Linear.eval_term] at hlb <;> rw [hla, hlb]
    exact mul_comm _ _
  · cases h

theorem inequality_sound {get : Nat → Dom} (hv : ∀ i, v i ∈ get i)
    {sorts : Array (Option Srt)} (hlinks : ∀ ls, (links p sorts get ls).Sound v) {s : Source}
    {x : Linear} (h : inequality p sorts p.linears get s = some x) : 0 ≤ x.eval (numOf v) := by
  induction s generalizing x with
  | times s t nodes =>
    simp only [inequality, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    rw [eval_times (fun _ _ _ => productOf_sound hp) h]
    exact mul_nonneg (simpleInequality_sound hp hv hlinks hx) (simpleInequality_sound hp hv hlinks hy)
  | add w s t hs ht =>
    simp only [inequality, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have := Linear.tighten_nonneg _ (hs hx)
    have := ht hy
    simp only [Linear.eval_add, Linear.eval_scale]
    positivity
  | _ => exact simpleInequality_sound hp hv hlinks h

theorem combine_sound {get : Nat → Dom} (hv : ∀ i, v i ∈ get i)
    {sorts : Array (Option Srt)} (hlinks : ∀ ls, (links p sorts get ls).Sound v)
    (weights : List (Nat × Source)) :
    0 ≤ (combine p sorts p.linears get weights).eval (numOf v) := by
  unfold combine
  have h0 : 0 ≤ ({} : Linear).eval (numOf v) := by simp [Linear.eval, Linear.evalTerms]
  generalize ({} : Linear) = sum at h0
  induction weights generalizing sum with
  | nil => exact h0
  | cons w ws ih =>
    obtain ⟨w, s⟩ := w
    rw [List.foldl_cons]
    refine ih _ ?_
    dsimp only
    split
    · next x hx =>
      have := Linear.tighten_nonneg _ (inequality_sound hp hv hlinks hx)
      simp only [Linear.eval_add, Linear.eval_scale]
      positivity
    · exact h0

end

theorem linear_implied_sound {get : Nat → Dom} (hv : ∀ i, v i ∈ get i) {x : Linear}
    (h : 0 ≤ x.eval (numOf v)) : ∀ z ∈ x.implied get, v z.1 ∈ z.2 := by
  unfold Linear.implied
  split
  · next ht =>
    split
    · next hc => simp [Linear.eval, ht, Linear.evalTerms] at h; omega
    · simp
  · next i a ht =>
    split
    · next I hd =>
      have hvi := hv i
      rw [hd] at hvi
      obtain ⟨n, hn, _⟩ := Dom.mem_num.1 hvi
      simp only [Linear.eval, ht, Linear.evalTerms, numOf_eq hn, add_zero] at h
      split
      · next ha =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        refine Dom.mem_num_of hn (Itv.mem_atLeast.2 ?_)
        have : -n ≤ x.const / a := (Int.le_ediv_iff_mul_le ha).2 (by linarith [mul_comm a n])
        omega
      · split
        · next ha =>
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
          refine Dom.mem_num_of hn (Itv.mem_atMost.2 ?_)
          exact (Int.le_ediv_iff_mul_le (by omega)).2 (by linarith [mul_comm a n])
        · simp
    · simp
  · simp

/-- What a weighted sum of inequalities implies about domains is true. -/
theorem combine_implied_sound {p : Problem}
    (hp : ∀ i (hi : i < p.nodes.size), p.nodes[i].op.Spec (p.nodes[i].args.map v) (v i))
    {get : Nat → Dom} (hv : ∀ i, v i ∈ get i)
    {sorts : Array (Option Srt)} (hlinks : ∀ ls, (links p sorts get ls).Sound v)
    (weights : List (Nat × Source)) :
    ∀ z ∈ (combine p sorts p.linears get weights).tighten.implied get, v z.1 ∈ z.2 :=
  linear_implied_sound hv (Linear.tighten_nonneg _ (combine_sound hp hv hlinks weights))

end Eremos
