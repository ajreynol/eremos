import Eremos.LinearReal
import EremosProofs.Linear
import EremosProofs.Rules
import Mathlib.Tactic.FieldSimp

/-!
# Linear arithmetic with real numbers is sound

`realOf v i` is the real number that the value of term `i` is or stands for, or `0` if there is
none. Every node equals its expression (`quotients_sound`), every inequality taken from the domains
holds (`realInequality_sound`), and so does every sum of them.
-/

namespace Eremos

open Smtm

/-- The real number that a value is or stands for. -/
noncomputable def SmtValue.real : SmtValue → ℝ
  | .Real x => x
  | v => ((num? v).getD 0 : Int)

noncomputable def realOf (v : Nat → SmtValue) (i : Nat) : ℝ := SmtValue.real (v i)

theorem realOf_real {v : Nat → SmtValue} {i : Nat} {x : ℝ} (h : v i = .Real x) : realOf v i = x := by
  simp [realOf, h, SmtValue.real]

theorem realOf_num {v : Nat → SmtValue} {i : Nat} (h : (num? (v i)).isSome = true) :
    realOf v i = (numOf v i : ℝ) := by
  unfold realOf numOf
  generalize v i = w at h
  cases w <;> first | rfl | simp [num?] at h

namespace Linear

/-- The value of an expression over the real numbers. -/
noncomputable def evalRealTerms (f : Nat → ℝ) : List (Nat × Int) → ℝ
  | [] => 0
  | (i, a) :: as => a * f i + evalRealTerms f as

noncomputable def evalReal (f : Nat → ℝ) (x : Linear) : ℝ := x.const + evalRealTerms f x.terms

variable (f : Nat → ℝ)

@[simp] theorem evalReal_term (i : Nat) : (term i).evalReal f = f i := by
  simp [term, evalReal, evalRealTerms]

@[simp] theorem evalReal_const (k : Int) : ({ const := k } : Linear).evalReal f = k := by
  simp [evalReal, evalRealTerms]

theorem evalRealTerms_merge (as bs : List (Nat × Int)) :
    evalRealTerms f (merge as bs) = evalRealTerms f as + evalRealTerms f bs := by
  fun_induction merge as bs with
  | case1 => simp [evalRealTerms]
  | case2 => simp [evalRealTerms]
  | case3 i a as j b bs h ih => simp only [evalRealTerms] at ih ⊢; rw [ih]; ring
  | case4 i a as j b bs h h' ih => simp only [evalRealTerms] at ih ⊢; rw [ih]; ring
  | case5 i a as j b bs h h' h0 ih =>
    obtain rfl : i = j := by omega
    simp only [evalRealTerms]
    rw [ih, show b = -a by omega]; push_cast; ring
  | case6 i a as j b bs h h' h0 ih =>
    obtain rfl : i = j := by omega
    simp only [evalRealTerms]
    rw [ih]; push_cast; ring

@[simp] theorem evalReal_add (x y : Linear) :
    (x.add y).evalReal f = x.evalReal f + y.evalReal f := by
  simp only [add, evalReal, evalRealTerms_merge]; push_cast; ring

@[simp] theorem evalReal_scale (k : Int) (x : Linear) :
    (x.scale k).evalReal f = k * x.evalReal f := by
  unfold scale
  split
  · next h => simp [h, evalReal, evalRealTerms]
  · have : ∀ as : List (Nat × Int),
        evalRealTerms f (as.map fun (i, a) => (i, k * a)) = k * evalRealTerms f as := by
      intro as
      induction as with
      | nil => simp [evalRealTerms]
      | cons a as ih => simp only [List.map_cons, evalRealTerms, ih]; push_cast; ring
    simp only [evalReal, this]; push_cast; ring

theorem evalReal_of_isEmpty {x : Linear} (h : x.terms.isEmpty = true) :
    x.evalReal f = x.const := by
  simp [evalReal, List.isEmpty_iff.1 h, evalRealTerms]

/-- If all terms are integers, then so is the value. -/
theorem evalReal_of_isInteger {v : Nat → SmtValue} {sorts : Array (Option Srt)}
    (hs : ∀ i, (sorts.getD i none).any Srt.isNumber = true → (num? (v i)).isSome = true)
    {x : Linear} (h : x.isInteger sorts = true) : x.evalReal (realOf v) = (x.eval (numOf v) : ℝ) := by
  have : ∀ as : List (Nat × Int), (as.all fun (i, _) => (sorts.getD i none).any Srt.isNumber) →
      evalRealTerms (realOf v) as = (evalTerms (numOf v) as : ℝ) := by
    intro as
    induction as with
    | nil => simp [evalRealTerms, evalTerms]
    | cons a as ih =>
      intro h
      rw [List.all_cons, Bool.and_eq_true] at h
      simp only [evalRealTerms, evalTerms, ih h.2, realOf_num (hs _ h.1)]
      push_cast; ring
  simp only [evalReal, eval, this x.terms h]
  push_cast; ring

theorem isInteger_tighten {sorts : Array (Option Srt)} {x : Linear} (h : x.isInteger sorts = true) :
    x.tighten.isInteger sorts = true := by
  unfold tighten
  dsimp only
  split
  · exact h
  · split
    · simpa [isInteger, List.all_map, Function.comp_def] using h
    · exact h

end Linear

/-! ## Expressions with a denominator -/

namespace Quotient

variable {f : Nat → ℝ} {r s : ℝ} {x y : Quotient}

/-- The expression has the value `r`. -/
def Is (f : Nat → ℝ) (r : ℝ) (x : Quotient) : Prop := 0 < x.den ∧ x.sum.evalReal f = x.den * r

theorem is_term (i : Nat) : (term i).Is f (f i) := by simp [Is, term]

theorem is_const (q : Rat) : (const q).Is f q := by
  refine ⟨q.den_pos, ?_⟩
  have : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  simp only [const, Linear.evalReal_const]
  nth_rewrite 3 [← Rat.num_div_den q]
  push_cast
  field_simp

theorem is_reduce (h : x.Is f r) : x.reduce.Is f r := by
  unfold reduce
  split
  · exact h
  · dsimp only
    split
    · exact h
    · next hg =>
      split
      · next hdvd =>
        have hg : 0 < (x.den.gcd x.sum.const.natAbs).gcd x.sum.divisor := by omega
        generalize (x.den.gcd x.sum.const.natAbs).gcd x.sum.divisor = g at hg hdvd
        obtain ⟨hden, hconst, hterms⟩ := hdvd
        obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero hden
        obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hconst
        have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
        have hterms : Linear.evalRealTerms f x.sum.terms =
            g * Linear.evalRealTerms f (x.sum.terms.map fun (i, a) => (i, a / (g : Int))) := by
          generalize x.sum.terms = as at hterms
          induction as with
          | nil => simp [Linear.evalRealTerms]
          | cons a as ih =>
            simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hterms
            obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hterms.1
            simp only [List.map_cons, Linear.evalRealTerms, ih hterms.2]
            rw [hb, Int.mul_ediv_cancel_left _ (by omega)]
            push_cast; ring
        obtain ⟨hpos, h⟩ := h
        rw [Linear.evalReal, hterms, hc, hd] at h
        rw [hd] at hpos ⊢
        rw [hc]
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [Nat.mul_div_cancel_left _ hg]
          exact Nat.pos_of_mul_pos_left hpos
        · simp only [Linear.evalReal]
          rw [Nat.mul_div_cancel_left _ hg, Int.mul_ediv_cancel_left _ (by omega)]
          push_cast at h
          refine mul_left_cancel₀ hg' ?_
          linarith
      · exact h

theorem is_add (hx : x.Is f r) (hy : y.Is f s) : (x.add y).Is f (r + s) := by
  unfold add
  split
  · next h => exact ⟨hx.1, by simp only [Linear.evalReal_add, hx.2, hy.2, h]; ring⟩
  · refine is_reduce ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
    simp only [Linear.evalReal_add, Linear.evalReal_scale, hx.2, hy.2]
    push_cast; ring

theorem is_scale (q : Rat) (hx : x.Is f r) : (x.scale q).Is f (q * r) := by
  refine is_reduce ⟨Nat.mul_pos hx.1 q.den_pos, ?_⟩
  have : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  simp only [Linear.evalReal_scale, hx.2]
  nth_rewrite 3 [← Rat.num_div_den q]
  push_cast
  field_simp

theorem eq_of_const? {q : Rat} (hx : x.Is f r) (h : x.const? = some q) : r = q := by
  unfold const? at h
  split at h
  · next he =>
    rw [Option.some.injEq] at h
    have h2 := hx.2
    have : (x.den : ℝ) ≠ 0 := by exact_mod_cast hx.1.ne'
    rw [Linear.evalReal_of_isEmpty f he] at h2
    rw [← h, Rat.mkRat_eq_div]
    push_cast
    rw [h2]; field_simp
  · cases h

theorem is_orTerm {i : Nat} (hx : x.Is f (f i)) : (x.orTerm i).Is f (f i) := by
  unfold orTerm
  split
  · exact is_term i
  · exact hx

end Quotient

/-! ## Nodes -/

variable {v : Nat → SmtValue} {sorts : Array (Option Srt)}
  (hs : ∀ i, (sorts.getD i none).any Srt.isNumber = true → (num? (v i)).isSome = true)

include hs in
theorem quotient_node_sound {linear : Nat → Linear} {get : Nat → Quotient}
    (hl : ∀ a, (linear a).eval (numOf v) = numOf v a) (hget : ∀ a, (get a).Is (realOf v) (realOf v a))
    {i : Nat} {n : Node} (h : n.op.Spec (n.args.map v) (v i)) :
    (n.quotient sorts linear get i).Is (realOf v) (realOf v i) := by
  obtain ⟨op, args⟩ := n
  unfold Node.quotient
  dsimp only at h ⊢
  split
  · next q =>
    generalize hi : v i = w at h
    cases h
    rw [realOf_real hi]
    exact Quotient.is_const q
  · next a b =>
    obtain ⟨x, y, hargs, hi⟩ := spec_realAdd h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    refine Quotient.is_orTerm ?_
    rw [realOf_real hi, ← realOf_real hargs.1, ← realOf_real hargs.2]
    exact Quotient.is_add (hget a) (hget b)
  · next a b =>
    obtain ⟨x, y, hargs, hi⟩ := spec_realMul h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    have hr : realOf v i = realOf v a * realOf v b := by
      rw [realOf_real hi, realOf_real hargs.1, realOf_real hargs.2]
    split
    · next q hq =>
      rw [hr, Quotient.eq_of_const? (hget a) hq]
      exact Quotient.is_scale q (hget b)
    · next q hq _ =>
      rw [hr, Quotient.eq_of_const? (hget b) hq, mul_comm]
      exact Quotient.is_scale q (hget a)
    · exact Quotient.is_term i
  · next a =>
    split
    · next hint =>
      obtain ⟨n, hargs, hi⟩ := spec_toReal h
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      refine ⟨Nat.one_pos, ?_⟩
      rw [Linear.evalReal_of_isInteger hs hint, hl, numOf_numeral hargs, realOf_real hi]
      simp
    · exact Quotient.is_term i
  · exact Quotient.is_term i

section

variable {p : Problem}
  (hp : ∀ i (hi : i < p.nodes.size), p.nodes[i].op.Spec (p.nodes[i].args.map v) (v i))
include hs hp

theorem quotients_sound (i : Nat) :
    ((p.quotients sorts p.linears).getD i (.term i)).Is (realOf v) (realOf v i) := by
  have key : ∀ (n : Nat) (hn : n ≤ p.nodes.size) (i : Nat),
      ((Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array Quotient)) fun i h done =>
        done.push ((p.nodes[i]'(by omega)).quotient sorts (fun a => p.linears.getD a (.term a))
          (fun a => done.getD a (.term a)) i)).getD i (.term i)).Is (realOf v) (realOf v i) ∧
      (Nat.fold n (init := (Array.mkEmpty p.nodes.size : Array Quotient)) fun i h done =>
        done.push ((p.nodes[i]'(by omega)).quotient sorts (fun a => p.linears.getD a (.term a))
          (fun a => done.getD a (.term a)) i)).size = n := by
    intro n
    induction n with
    | zero => intro _ i; simpa using Quotient.is_term i
    | succ n ih =>
      intro hn i
      have hsize := (ih (by omega) i).2
      have hget := fun a => (ih (by omega) a).1
      rw [Nat.fold_succ]
      refine ⟨?_, by rw [Array.size_push, hsize]⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsize]
      split
      · next h =>
        subst h
        exact quotient_node_sound hs (linears_sound hp) hget (hp i (by omega))
      · rw [← Array.getD_eq_getD_getElem?]
        exact hget i
  exact (key p.nodes.size (Nat.le_refl _) i).1

/-! ## Inequalities -/

omit hs hp

/-- The inequality holds. -/
def Positive.Holds (f : Nat → ℝ) (x : Positive) : Prop :=
  0 ≤ x.sum.evalReal f ∧ (x.strict = true → 0 < x.sum.evalReal f)

theorem Positive.between_holds {f : Nat → ℝ} {x y : Quotient} {r s : ℝ} {strict : Bool}
    (hx : x.Is f r) (hy : y.Is f s) (h : r ≤ s) (h' : strict = true → r < s) :
    (between x y strict).Holds f := by
  obtain ⟨hpos, hsum⟩ := Quotient.is_add hy (Quotient.is_scale (-1) hx)
  have hpos : (0 : ℝ) < ((y.add (x.scale (-1))).den : ℝ) := by exact_mod_cast hpos
  simp only [Holds, between]
  rw [hsum]
  push_cast
  exact ⟨mul_nonneg hpos.le (by linarith), fun hs => mul_pos hpos (by linarith [h' hs])⟩

theorem Positive.compare_holds {f : Nat → ℝ} {x y : Quotient} {r s : ℝ} {upper : Bool}
    (hx : x.Is f r) (hy : y.Is f s) (h : r = s) : (compare upper x y).Holds f := by
  unfold compare
  split
  · exact between_holds hx hy h.le (by simp)
  · exact between_holds hy hx h.ge (by simp)

theorem Positive.add_holds {f : Nat → ℝ} {x y : Positive} (hx : x.Holds f) (hy : y.Holds f)
    (w : Nat) : (x.add w y).Holds f := by
  simp only [Holds, add, Linear.evalReal_add, Linear.evalReal_scale, Bool.or_eq_true,
    Bool.and_eq_true, bne_iff_ne]
  have hw : (0 : ℝ) ≤ ((w : Int) : ℝ) := by positivity
  have hwy := mul_nonneg hw hy.1
  refine ⟨add_nonneg hx.1 hwy, ?_⟩
  rintro (h | ⟨h, h0⟩)
  · exact add_pos_of_pos_of_nonneg (hx.2 h) hwy
  · have hw : (0 : ℝ) < ((w : Int) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    exact add_pos_of_nonneg_of_pos hx.1 (mul_pos hw (hy.2 h))

theorem Positive.not_holds {f : Nat → ℝ} {x : Positive} (h : x.isFalse = true) : ¬ x.Holds f := by
  simp only [isFalse, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  intro hx
  rw [Holds, Linear.evalReal_of_isEmpty f h.1] at hx
  rcases h.2 with h | ⟨hs, h⟩
  · have : (x.sum.const : ℝ) < 0 := by exact_mod_cast h
    linarith [hx.1]
  · have := hx.2 hs
    rw [h] at this; simp at this

include hs

theorem Positive.round_holds {x : Positive} (h : x.Holds (realOf v)) :
    (x.round sorts).Holds (realOf v) := by
  unfold round
  split
  · next hint =>
    rw [Holds, Linear.evalReal_of_isInteger hs hint] at h
    have h0 : 0 ≤ (if x.strict then x.sum.add { const := -1 } else x.sum).eval (numOf v) := by
      split
      · next hx =>
        have : 0 < x.sum.eval (numOf v) := by exact_mod_cast h.2 hx
        rw [Linear.eval_add, Linear.eval_const]; omega
      · exact_mod_cast h.1
    have h1 := Linear.tighten_nonneg _ h0
    refine ⟨?_, by simp⟩
    have hint : (if x.strict then x.sum.add { const := -1 } else x.sum).isInteger sorts = true := by
      split
      · have : Linear.merge x.sum.terms [] = x.sum.terms := by
          cases x.sum.terms <;> simp [Linear.merge]
        rw [Linear.isInteger, Linear.add, this]
        exact hint
      · exact hint
    rw [Linear.evalReal_of_isInteger hs (Linear.isInteger_tighten hint)]
    exact_mod_cast h1
  · exact h

include hp

theorem realInequality_sound {get : Nat → Dom} (hv : ∀ i, v i ∈ get i)
    (hlinks : ∀ ls, (links p sorts get ls).Sound v) {s : RealSource} {x : Positive}
    (h : realInequality p sorts p.linears (p.quotients sorts p.linears) get s = some x) :
    x.Holds (realOf v) := by
  have hq := quotients_sound hs hp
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
  have hspec : ∀ {i : Nat} {n : Node}, p.nodes[i]? = some n → n.op.Spec (n.args.map v) (v i) := by
    intro i n h
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 h
    exact hp i hi
  unfold realInequality at h
  dsimp only at h
  split at h
  · obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · next hint =>
      cases h
      have := inequality_sound hp hv hlinks hy
      refine ⟨?_, by simp⟩
      rw [Linear.evalReal_of_isInteger hs hint]
      exact_mod_cast this
    · cases h
  · next i l upper =>
    split at h
    · next S hS =>
      split at h
      · next hl =>
        cases h
        obtain ⟨x, hx, hmem⟩ := hS ▸ hv i
        have := Span.of_within hl hmem
        have hi := hq i
        rw [realOf_real hx] at hi
        unfold Positive.compare
        split
        · next hu =>
          rw [ite_eq_left hu] at this
          exact Positive.between_holds hi (Quotient.is_const _) this.1 this.2
        · next hu =>
          rw [ite_eq_right hu] at this
          exact Positive.between_holds (Quotient.is_const _) hi this.1 this.2
      · cases h
    · cases h
  · next i upper =>
    split at h
    · next a b hn =>
      obtain ⟨x, y, c, hargs, hi, hc⟩ := spec_realLe (hspec hn)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      have hx := hq a; have hy := hq b
      rw [realOf_real hargs.1] at hx
      rw [realOf_real hargs.2] at hy
      split at h
      · next ht =>
        cases h
        exact Positive.between_holds hx hy (hc.1 ((hbool hi).1 ht)) (by simp)
      · split at h
        · next hf =>
          cases h
          have : y < x := not_le.1 fun h => by simpa [(hbool hi).2 hf] using hc.2 h
          exact Positive.between_holds hy hx this.le fun _ => this
        · cases h
    · next a b hn =>
      obtain ⟨u, w, c, hargs, hr, hc⟩ := spec_eq (hspec hn)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      split at h
      · next ht =>
        have hab : v a = v b := by rw [hargs.1, hargs.2, hc.1 ((hbool hr).1 ht)]
        cases h
        exact Positive.compare_holds (hq a) (hq b) (congrArg SmtValue.real hab)
      · cases h
    · next c a b hn =>
      obtain ⟨t, u, w, hargs, hr⟩ := spec_ite (hspec hn)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      split at h
      · next ht =>
        rw [(hbool hargs.1).1 ht, ite_eq_left rfl, ← hargs.2.1] at hr
        cases h
        exact Positive.compare_holds (hq i) (hq a) (congrArg SmtValue.real hr)
      · split at h
        · next hf =>
          rw [(hbool hargs.1).2 hf, ite_eq_right Bool.false_ne_true, ← hargs.2.2] at hr
          cases h
          exact Positive.compare_holds (hq i) (hq b) (congrArg SmtValue.real hr)
        · cases h
    · next a b hn =>
      obtain ⟨x, y, hargs, hi⟩ := spec_realAdd (hspec hn)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      cases h
      exact Positive.compare_holds (hq i) (Quotient.is_add (hq a) (hq b))
        (by rw [realOf_real hi, realOf_real hargs.1, realOf_real hargs.2])
    · next a hn =>
      obtain ⟨x, hargs, hi⟩ := spec_floor (hspec hn)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      have hx := hq a
      rw [realOf_real hargs] at hx
      have ht := Quotient.is_term (f := realOf v) i
      rw [realOf_num (by rw [hi]; rfl), numOf_numeral hi] at ht
      split at h <;> cases h
      · exact Positive.between_holds ht hx (Int.floor_le x) (by simp)
      · have := Int.lt_floor_add_one x
        exact Positive.between_holds hx (Quotient.is_add ht (Quotient.is_const 1))
          (by push_cast; exact this.le) fun _ => by push_cast; exact this
    · cases h
  · next i k first upper =>
    split at h
    · next a b hn =>
      obtain ⟨x, y, hargs, hi⟩ := spec_realMul (hspec hn)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      have hx := Dom.mem_span (hargs.1 ▸ hv a)
      have hy := Dom.mem_span (hargs.2 ▸ hv b)
      cases first <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> split at h <;>
        try (cases h; done)
      · next hk =>
        cases h
        refine Positive.compare_holds (hq i) (Quotient.is_scale k (hq a)) ?_
        rw [realOf_real hi, realOf_real hargs.1, Span.eq_of_point? hy hk, mul_comm]
      · next hk =>
        cases h
        refine Positive.compare_holds (hq i) (Quotient.is_scale k (hq b)) ?_
        rw [realOf_real hi, realOf_real hargs.2, Span.eq_of_point? hx hk]
    · next a b hn =>
      obtain ⟨x, y, z, hargs, hi, hz⟩ := spec_realDiv (hspec hn)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      split at h
      · next hk =>
        cases h
        have hy := Span.eq_of_point? (Dom.mem_span (hargs.2 ▸ hv b)) hk.2
        have h0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.1
        refine Positive.compare_holds (hq a) (Quotient.is_scale k (hq i)) ?_
        rw [realOf_real hi, realOf_real hargs.1, hz (hy ▸ h0), hy]
        field_simp
      · cases h
    · cases h
  · next ls a b =>
    split at h
    · next hab =>
      cases h
      exact Positive.between_holds (hq a) (hq b) (congrArg SmtValue.real ((hlinks ls).same hab)).le (by simp)
    · cases h
  all_goals cases h

/-- A sum of inequalities that is false shows that there is no such model. -/
theorem combineReal_sound {get : Nat → Dom} (hv : ∀ i, v i ∈ get i)
    (hlinks : ∀ ls, (links p sorts get ls).Sound v) (weights : List (Nat × RealSource)) :
    (combineReal p sorts p.linears (p.quotients sorts p.linears) get weights).Holds (realOf v) := by
  unfold combineReal
  have h0 : ({} : Positive).Holds (realOf v) := by
    simp [Positive.Holds, Linear.evalReal, Linear.evalRealTerms]
  generalize ({} : Positive) = sum at h0
  induction weights generalizing sum with
  | nil => exact h0
  | cons w ws ih =>
    obtain ⟨w, s⟩ := w
    rw [List.foldl_cons]
    refine ih _ ?_
    dsimp only
    split
    · next x hx =>
      exact Positive.add_holds h0 (Positive.round_holds hs (realInequality_sound hs hp hv hlinks hx)) w
    · exact h0

end

/-- Terms of these sorts stand for integers. -/
theorem Problem.num_of_sorts {p : Problem} {M : SmtModel} (hM : model_wf M) (i : Nat)
    (h : (p.sorts.getD i none).any Srt.isNumber = true) : (num? (p.den M i)).isSome = true := by
  obtain ⟨s, hs, hn⟩ := (Option.any_eq_true _ _).1 h
  have ht := p.typeof_den hM (i := i) (s := s) (by simpa [Problem.sortOf] using hs)
  cases s with
  | bool => obtain ⟨b, hb⟩ := eq_boolean_of_typeof ht; simp [hb]
  | int => obtain ⟨n, hn⟩ := eq_numeral_of_typeof ht; simp [hn]
  | word w => obtain ⟨n, hlt, hn⟩ := eq_wordValue_of_typeof ht; simp [hn, num?_wordValue hlt]
  | _ => cases hn

end Eremos
