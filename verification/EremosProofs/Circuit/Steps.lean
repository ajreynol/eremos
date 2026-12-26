import Eremos.Circuit.Steps
import EremosProofs.Circuit.Wires
import EremosProofs.Cover.Axioms
import EremosProofs.Polynomial

/-!
# Circuits built in any steps are right

For some inputs, the wires of every node read the value that it has in a model of the problem. So a
search may choose the steps as it likes.
-/

namespace Eremos.Circuit

open Smtm SmtEval Std.Sat Std.Tactic.BVDecide

namespace Build

variable {a : BVBit → Bool} {value : Nat → SmtValue}

theorem reads_extendNodes {b : Build} (h : b.Reads a value) (more : Nat) :
    (b.extendNodes more).Reads a value := by
  obtain ⟨g, done, fits⟩ := b
  intro i w hw
  obtain ⟨u, hu, rfl⟩ := wires_eq_some hw
  have hu' : (done ++ Array.replicate more none)[i]? = some (some u) := hu
  rw [Array.getElem?_append] at hu'
  split at hu'
  · exact h i _ (wires_of_done (b := ⟨g, done, fits⟩) hu')
  · simp [Array.getElem?_replicate] at hu'

end Build

/-! ## What is known -/

/-- What is known about the nodes is true. -/
def Holds (value : Nat → SmtValue) (known : Array (Option Bool)) : Prop :=
  ∀ (i : Nat) (b : Bool), known[i]? = some (some b) → value i = .Boolean b

/-- The same, and no node is both true and false. -/
def Known.Holds (value : Nat → SmtValue) (k : Known) : Prop :=
  k.isRefuted = false ∧ Circuit.Holds value k.values

theorem Known.Holds.set {value : Nat → SmtValue} {k : Known} (h : k.Holds value) {i : Nat} {b : Bool}
    (hb : value i = .Boolean b) : (k.set i b).Holds value := by
  obtain ⟨values, isRefuted⟩ := k
  obtain ⟨hr, h⟩ := h
  dsimp only at hr h
  subst hr
  unfold Known.set
  dsimp only
  split
  · next c hc =>
    have := (h i c hc).symm.trans hb
    rw [SmtValue.Boolean.injEq] at this
    subst this
    exact ⟨by simp, h⟩
  · refine ⟨rfl, fun j c hc => ?_⟩
    dsimp only at hc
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

/-- Numbers below `2 ^ w` are equal if they are equal modulo `2 ^ w`. -/
theorem sub_modEq_zero {w m n : Nat} (hm : m < 2 ^ w) (hn : n < 2 ^ w) :
    (m : Int) - n ≡ 0 [ZMOD (2 ^ w : Nat)] ↔ m = n := by
  constructor
  · intro h
    have : (m : Int) ≡ n [ZMOD (2 ^ w : Nat)] := by simpa using h.add_right (n : Int)
    have := this.eq
    rwa [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hm),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hn), Int.natCast_inj] at this
  · rintro rfl
    rw [sub_self]

section

variable {p : Problem} (hp : p.wellFormed = true) {M : SmtModel} (hM : model_wf M)
include hp hM

theorem facts_hold (htrue : p.True M) : (facts p).Holds (p.den M) := by
  unfold facts
  have hstart : (p.asserts.foldl (init := { values := Array.replicate p.nodes.size none })
      fun (known : Known) a => known.set a true).Holds (p.den M) := by
    rw [← Array.foldl_toList]
    have : ∀ a ∈ p.asserts.toList, p.den M a = .Boolean true :=
      fun a ha => htrue a (Array.mem_toList_iff.1 ha)
    revert this
    generalize hs : ({ values := Array.replicate p.nodes.size none } : Known) = start
    have h0 : start.Holds (p.den M) := by
      subst hs
      exact ⟨rfl, fun i b h => by simp [Array.getElem?_replicate] at h⟩
    clear hs
    generalize p.asserts.toList = l
    induction l generalizing start with
    | nil => exact fun _ => h0
    | cons a l ih =>
      intro h
      simp only [List.mem_cons, forall_eq_or_imp] at h
      exact ih _ (h0.set h.1) h.2
  revert hstart
  generalize p.asserts.foldl (init := { values := Array.replicate p.nodes.size none })
    (fun (known : Known) a => known.set a true) = known
  generalize p.nodes.size = n
  induction n generalizing known with
  | zero => exact id
  | succ i ih =>
    intro h
    unfold facts.go
    have hspec : ∀ n b, p.nodes[i]? = some n → known.values[i]? = some (some b) →
        n.op.Spec (n.args.map (p.den M)) (.Boolean b) := by
      intro n b hn hb
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 hn
      rw [← h.2 i b hb]
      exact p.spec hp hM hi
    refine ih _ ?_
    split
    · next hn hk => exact h.set (spec_not (hspec _ _ hn hk))
    · next hn hk =>
      have := spec_and (hspec _ _ hn hk) rfl
      exact (h.set this.1).set this.2
    · next hn hk =>
      have := spec_or (hspec _ _ hn hk) rfl
      exact (h.set this.1).set this.2
    · exact h

/-! ## Terms that are equal -/

theorem areEqual_sound {x y : Nat} (h : (Context.of p).areEqual x y = true) :
    p.den M x = p.den M y := by
  unfold Context.areEqual at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · rfl
  split at h
  · next w hx =>
    rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hx : p.sortOf x = some (.word w) := hx
    have hy : p.sortOf y = some (.word w) := h.1
    exact Cover.eq_of_sums hp hM hx ((p.typeof_den hM hx).trans (p.typeof_den hM hy).symm) h.2
  · cases h

theorem areDifferent_sound {x y : Nat} (h : (Context.of p).areDifferent x y = true) :
    p.den M x ≠ p.den M y := by
  unfold Context.areDifferent at h
  split at h
  · next w hx =>
    dsimp only at h
    rw [Bool.and_eq_true, List.isEmpty_iff, bne_iff_ne] at h
    exact Cover.ne_of_sums hp hM hx h.1 h.2
  · cases h

/-- What a node says if it is an equation between two terms, in any order. -/
theorem isEquation_sound {e x y : Nat} (h : (Context.of p).isEquation e x y = true) :
    ∃ b : Bool, p.den M e = .Boolean b ∧ (b = true ↔ p.den M x = p.den M y) := by
  unfold Context.isEquation at h
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  rcases h with h | h
  · obtain ⟨u, v, b, hargs, hb, hiff⟩ := spec_eq (spec_node hp hM h)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    exact ⟨b, hb, by rw [hiff, hargs.1, hargs.2]⟩
  · obtain ⟨u, v, b, hargs, hb, hiff⟩ := spec_eq (spec_node hp hM h)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    exact ⟨b, hb, by rw [hiff, hargs.1, hargs.2, eq_comm]⟩

theorem equation_holds (hknown : (facts p).Holds (p.den M)) {e x y : Nat}
    (ht : (Context.of p).isTrue e = true) (h : (Context.of p).isEquation e x y = true) :
    p.den M x = p.den M y := by
  unfold Context.isTrue at ht
  rw [beq_iff_eq] at ht
  obtain ⟨b, hb, hiff⟩ := isEquation_sound hp hM h
  have := (hknown.2 e true ht).symm.trans hb
  rw [SmtValue.Boolean.injEq] at this
  exact hiff.1 this.symm

theorem number_sound (x : Nat) :
    ((Context.of p).number x).eval (numOf (p.den M)) = numOf (p.den M) x := by
  unfold Context.number
  split
  · next k h =>
    have := spec_int (spec_node hp hM h)
    simp [numOf_numeral this]
  · exact linears_sound (fun i hi => p.spec hp hM (i := i) hi) x

/-- What a node says that compares integers. -/
theorem comparison_sound {i : Nat} {isEquation : Bool} {x : Linear}
    (h : (Context.of p).comparison i = some (isEquation, x)) :
    p.den M i = .Boolean (if isEquation then decide (x.eval (numOf (p.den M)) = 0)
      else decide (x.eval (numOf (p.den M)) ≤ 0)) := by
  unfold Context.comparison at h
  split at h
  · next a b hi =>
    split at h
    · next hsort =>
      rw [beq_iff_eq] at hsort
      cases h
      obtain ⟨u, v, c, hargs, hr, hiff⟩ := spec_eq (spec_node hp hM hi)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      obtain ⟨m, hm⟩ := eq_numeral_of_typeof (p.typeof_den hM (show p.sortOf a = some .int from hsort))
      have hspec := spec_node hp hM hi
      simp only [List.map_cons, List.map_nil, hm] at hspec
      obtain ⟨n, hn⟩ : ∃ n, p.den M b = .Numeral n := by
        generalize p.den M b = w at hspec
        generalize p.den M i = r at hspec
        cases hspec with
        | eq ht _ => exact eq_numeral_of_typeof (ht.symm.trans rfl)
      rw [hr]
      congr 1
      rw [Bool.eq_iff_iff, hiff, ← hargs.1, ← hargs.2, hm, hn]
      simp only [ite_true, decide_eq_true_eq, SmtValue.Numeral.injEq, Linear.eval_sub,
        number_sound hp hM, numOf_numeral hm, numOf_numeral hn, sub_eq_zero]
    · cases h
  · next a b hi =>
    cases h
    obtain ⟨m, n, hargs, hr⟩ := spec_le (spec_node hp hM hi)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    rw [hr]
    congr 1
    simp only [Bool.false_eq_true, ite_false, decide_eq_decide, Linear.eval_sub, number_sound hp hM,
      numOf_numeral hargs.1, numOf_numeral hargs.2]
    omega
  · cases h

theorem expand_sound (terms : List Nat) : ∀ depth i : Nat,
    IsSum (p.den M) i ((Context.of p).expand terms depth i)
  | 0, i => isSum_exact (Linear.eval_term _ i)
  | depth + 1, i => by
    unfold Context.expand
    split
    · exact isSum_exact (Linear.eval_term _ i)
    · split
      · next n hn =>
        refine sum_node_sound (fun a => ?_) (expand_sound terms depth) (spec_node hp hM hn)
        split
        · next k hk =>
          obtain ⟨w, hlt, ha⟩ := literal_sound (fun i hi => p.spec hp hM (i := i) hi) a k hk
          rw [Linear.eval_const, numOf_word ha hlt]
        · exact Linear.eval_term _ a
      · exact isSum_exact (Linear.eval_term _ i)

theorem isPower_sound {w b k : Nat} (h : (Context.of p).isPower w b k = true) {y : Nat}
    (hb : p.den M b = wordValue w y) (hy : y < 2 ^ w) :
    numOf (p.den M) k ≡ (if y < w then 2 ^ y else 0 : Nat) [ZMOD (2 ^ w : Nat)] := by
  unfold Context.isPower at h
  split at h
  · next v o c hk =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, ho⟩ := h
    have hspec := spec_node hp hM hk
    obtain ⟨u, -, ho⟩ := literal_sound (fun i hi => p.spec hp hM (i := i) hi) o 1 ho
    generalize hr : p.den M k = r at hspec
    generalize hus : [o, c].map (p.den M) = us at hspec
    cases hspec with | @wordBinary _ _ x z hx hz =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
    obtain ⟨-, rfl⟩ := wordValue_inj (ho.symm.trans hus.1)
    obtain ⟨-, rfl⟩ := wordValue_inj (hb.symm.trans hus.2)
    rw [numOf_word hr (Nat.mod_lt _ (Nat.two_pow_pos _))]
    refine (natMod_modEq _ _).trans ?_
    rw [WordBinary.apply, one_mul]
  · cases h

theorem multiplyOut_sound (terms : List Nat) : ∀ depth i : Nat,
    IsPolynomial (p.den M) i ((Context.of p).multiplyOut terms depth i)
  | 0, i => isPolynomial_term i
  | depth + 1, i => by
    have ih := multiplyOut_sound terms depth
    unfold Context.multiplyOut
    split
    · exact isPolynomial_term i
    split
    · next w k hi =>
      obtain ⟨hv, -⟩ := spec_word (spec_node hp hM hi)
      exact isPolynomial_of hv (by rw [Polynomial.eval_constant]; rfl)
    · next w a hi =>
      have hspec := spec_node hp hM hi
      generalize hr : p.den M i = r at hspec
      generalize hus : [a].map (p.den M) = us at hspec
      cases hspec with | @wordUnary _ _ x hx =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
      refine isPolynomial_of hr ?_
      rw [Polynomial.eval_scale]
      have := (ih a _ _ hus hx).mul_left (-1)
      refine .trans (b := -1 * (x : Int)) (by simpa using this) (.trans ?_ (natMod_modEq _ _).symm)
      refine (Int.modEq_iff_dvd.2 ⟨1, ?_⟩)
      rw [WordUnary.apply]
      omega
    · next w a hi =>
      obtain ⟨x, hx, hus, hr⟩ := spec_wordNot (spec_node hp hM hi)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
      refine isPolynomial_of hr ?_
      rw [Polynomial.eval_add, Polynomial.eval_scale, Polynomial.eval_constant]
      have := ((ih a _ _ hus hx).mul_left (-1)).add_right (-1)
      refine .trans (b := -1 * (x : Int) + -1) (by simpa using this) (Int.modEq_iff_dvd.2 ⟨1, ?_⟩)
      omega
    · next w a b hi =>
      have hspec := spec_node hp hM hi
      generalize hr : p.den M i = r at hspec
      generalize hus : [a, b].map (p.den M) = us at hspec
      cases hspec with | @wordBinary _ _ x y hx hy =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
      refine isPolynomial_of hr ?_
      rw [Polynomial.eval_add]
      refine ((ih a _ _ hus.1 hx).add (ih b _ _ hus.2 hy)).trans (.trans ?_ (natMod_modEq _ _).symm)
      rw [WordBinary.apply, Nat.cast_add]
    · next w a b hi =>
      have hspec := spec_node hp hM hi
      generalize hr : p.den M i = r at hspec
      generalize hus : [a, b].map (p.den M) = us at hspec
      cases hspec with | @wordBinary _ _ x y hx hy =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
      refine isPolynomial_of hr ?_
      rw [Polynomial.eval_mul]
      refine ((ih a _ _ hus.1 hx).mul (ih b _ _ hus.2 hy)).trans (.trans ?_ (natMod_modEq _ _).symm)
      rw [WordBinary.apply, Nat.cast_mul]
    · next w a b hi =>
      have hspec := spec_node hp hM hi
      generalize hr : p.den M i = r at hspec
      generalize hus : [a, b].map (p.den M) = us at hspec
      cases hspec with | @wordBinary _ _ x y hx hy =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
      split
      · next k hk =>
        obtain ⟨u, -, hb⟩ := literal_sound (fun i hi => p.spec hp hM (i := i) hi) b k hk
        obtain ⟨-, rfl⟩ := wordValue_inj (hb.symm.trans hus.2)
        refine isPolynomial_of hr (.trans ?_ (natMod_modEq _ _).symm)
        rw [WordBinary.apply]
        split
        · rw [Polynomial.eval_scale]
          have := (ih a _ _ hus.1 hx).mul_left (2 ^ k : Nat)
          simpa [mul_comm] using this
        · rfl
      · split
        · next k hk =>
          have hpower := isPower_sound hp hM (by simpa using List.find?_some hk) hus.2 hy
          refine isPolynomial_of hr (.trans ?_ (natMod_modEq _ _).symm)
          rw [Polynomial.eval_mul, Polynomial.eval_term, WordBinary.apply]
          refine ((ih a _ _ hus.1 hx).mul hpower).trans ?_
          split <;> simp
        · exact isPolynomial_term i
    · exact isPolynomial_term i

/-- What the sums of two words that differ by `d` say. -/
theorem expand_sub_sound {terms : List Nat} {depth w x y : Nat} (hx : p.sortOf x = some (.word w))
    (hxy : __smtx_typeof_value (p.den M x) = __smtx_typeof_value (p.den M y)) :
    ∃ m n : Nat, m < 2 ^ w ∧ n < 2 ^ w ∧ p.den M x = wordValue w m ∧ p.den M y = wordValue w n ∧
      (((Context.of p).expand terms depth x).sub ((Context.of p).expand terms depth y)).eval
        (numOf (p.den M)) ≡ (m : Int) - n [ZMOD (2 ^ w : Nat)] := by
  have ht := Problem.typeof_den hM hx
  obtain ⟨m, hm, hmx⟩ := eq_wordValue_of_typeof ht
  obtain ⟨n, hn, hny⟩ := eq_wordValue_of_typeof (hxy.symm.trans ht)
  refine ⟨m, n, hm, hn, hmx, hny, ?_⟩
  rw [Linear.eval_sub]
  exact (expand_sound hp hM terms depth x w m hmx hm).sub (expand_sound hp hM terms depth y w n hny hn)

theorem Why.sound (hknown : (facts p).Holds (p.den M)) {i j : Nat} {why : Why}
    (h : why.holds (Context.of p) i j = true) : p.den M i = p.den M j := by
  cases why <;> simp only [Why.holds] at h
  case equation e =>
    rw [Bool.and_eq_true] at h
    exact equation_holds hp hM hknown h.1 h.2
  case written =>
    split at h
    · next w k hi =>
      split at h
      · next a l e hw =>
        rw [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨m, u, hargs, hr⟩ := spec_read (spec_node hp hM hi)
        obtain ⟨m', n, v, x, hargs', hw, hn⟩ := Cover.spec_write (spec_node hp hM hw)
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs hargs'
        rw [hw, SmtValue.Map.injEq] at hargs
        rw [hr, ← hargs.1, hn, ← hargs.2, areEqual_sound hp hM h.2, hargs'.2.1, ite_eq_left rfl,
          ← hargs'.2.2, h.1]
      · cases h
    · cases h
  case kept =>
    split at h
    · next w k a m hi hj =>
      split at h
      · next b l e hw =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hne⟩ := h
        obtain ⟨m, u, hargs, hr⟩ := spec_read (spec_node hp hM hi)
        obtain ⟨m₂, u₂, hargs₂, hs⟩ := spec_read (spec_node hp hM hj)
        obtain ⟨m', n, v, x, hargs', hw, hn⟩ := Cover.spec_write (spec_node hp hM hw)
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs hargs₂ hargs'
        rw [hw, SmtValue.Map.injEq] at hargs
        have hne := areDifferent_sound hp hM hne
        rw [hargs.2, hargs'.2.1] at hne
        rw [hargs₂.1, SmtValue.Map.injEq] at hargs'
        rw [hr, ← hargs.1, hn, ite_eq_right hne, hs, hargs'.1, ← hargs.2, ← hargs₂.2]
      · cases h
    · cases h
  case through e =>
    split at h
    · next a k b l hi hj =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, ht⟩, he⟩ := h
      obtain ⟨m, u, hargs, hr⟩ := spec_read (spec_node hp hM hi)
      obtain ⟨m₂, u₂, hargs₂, hs⟩ := spec_read (spec_node hp hM hj)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs hargs₂
      have := equation_holds hp hM hknown ht he
      rw [hargs.1, hargs₂.1, SmtValue.Map.injEq] at this
      rw [hr, hs, this, ← hargs.2, ← hargs₂.2]
    · cases h
  case mirrored =>
    split at h
    · next x y u v hi hj =>
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      have heq : (Context.of p).isEquation i x y = true := by unfold Context.isEquation; rw [hi]; simp
      have heq' : (Context.of p).isEquation j x y = true := by unfold Context.isEquation; rw [hj]; simp
      obtain ⟨b, hb, hiff⟩ := isEquation_sound hp hM heq
      obtain ⟨c, hc, hiff'⟩ := isEquation_sound hp hM heq'
      rw [hb, hc, SmtValue.Boolean.injEq, Bool.eq_iff_iff, hiff, hiff']
    · cases h
  case rearranged =>
    split at h
    · next e x f y hi hj =>
      rw [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      rw [comparison_sound hp hM hi, comparison_sound hp hM hj]
      rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | ⟨rfl, rfl⟩
      · rfl
      · simp only [ite_true, Linear.eval_scale]
        congr 2
        rw [eq_iff_iff]
        omega
    · cases h
  case summed terms depth =>
    split at h
    · next w hi =>
      rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have hi : p.sortOf i = some (.word w) := hi
      have hj : p.sortOf j = some (.word w) := h.1
      obtain ⟨m, n, hm, hn, hmi, hnj, hd⟩ := expand_sub_sound hp hM (terms := terms) (depth := depth) hi
        ((p.typeof_den hM hi).trans (p.typeof_den hM hj).symm)
      have := Linear.eval_wrap (f := numOf (p.den M)) w
        (((Context.of p).expand terms depth i).sub ((Context.of p).expand terms depth j))
      rw [h.2, Linear.eval_const] at this
      rw [hmi, hnj, (sub_modEq_zero hm hn).1 (hd.symm.trans this.symm)]
    · cases h
  case multiplied terms depth =>
    split at h
    · next w hi =>
      rw [Bool.and_eq_true, beq_iff_eq] at h
      have hi : p.sortOf i = some (.word w) := hi
      have hj : p.sortOf j = some (.word w) := h.1
      obtain ⟨m, hm, hmi⟩ := eq_wordValue_of_typeof (p.typeof_den hM hi)
      obtain ⟨n, hn, hnj⟩ := eq_wordValue_of_typeof (p.typeof_den hM hj)
      have := Polynomial.eval_of_isZero (f := numOf (p.den M)) h.2
      rw [Polynomial.eval_add, Polynomial.eval_scale] at this
      have hd := (multiplyOut_sound hp hM terms depth i w m hmi hm).add
        ((multiplyOut_sound hp hM terms depth j w n hnj hn).mul_left (-1))
      rw [hmi, hnj, (sub_modEq_zero hm hn).1 (.trans (by simpa [sub_eq_add_neg] using hd.symm) this)]
    · cases h
  case balanced terms depth =>
    split at h
    · next x y u v hi hj =>
      split at h
      · next w hx =>
        rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
        have hx : p.sortOf x = some (.word w) := hx
        have hu : p.sortOf u = some (.word w) := h.1
        have hi := spec_node hp hM hi
        have hj := spec_node hp hM hj
        obtain ⟨m, n, hm, hn, hmx, hny, hd⟩ := expand_sub_sound hp hM (terms := terms) (depth := depth) hx
          (spec_eq_typeof hi)
        obtain ⟨k, l, hk, hl, hku, hlv, he⟩ := expand_sub_sound hp hM (terms := terms) (depth := depth) hu
          (spec_eq_typeof hj)
        obtain ⟨_, _, b, hargs, hb, hiff⟩ := spec_eq hi
        obtain ⟨_, _, c, hargs', hc, hiff'⟩ := spec_eq hj
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs hargs'
        rw [← hargs.1, ← hargs.2, hmx, hny] at hiff
        rw [← hargs'.1, ← hargs'.2, hku, hlv] at hiff'
        rw [hb, hc]
        congr 1
        rw [Bool.eq_iff_iff, hiff, hiff']
        have hmn : wordValue w m = wordValue w n ↔ m = n := ⟨fun h => (wordValue_inj h).2, fun h => h ▸ rfl⟩
        have hkl : wordValue w k = wordValue w l ↔ k = l := ⟨fun h => (wordValue_inj h).2, fun h => h ▸ rfl⟩
        rw [hmn, hkl, ← sub_modEq_zero hm hn, ← sub_modEq_zero hk hl]
        rcases h.2 with h | h
        · have := Linear.eval_wrap (f := numOf (p.den M)) w
            ((((Context.of p).expand terms depth x).sub ((Context.of p).expand terms depth y)).sub
              (((Context.of p).expand terms depth u).sub ((Context.of p).expand terms depth v)))
          rw [h, Linear.eval_const, Linear.eval_sub] at this
          have key := this.trans (hd.sub he)
          constructor <;> intro h0
          · simpa using (h0.sub key.symm)
          · simpa using (key.symm.add h0)
        · have := Linear.eval_wrap (f := numOf (p.den M)) w
            ((((Context.of p).expand terms depth x).sub ((Context.of p).expand terms depth y)).add
              (((Context.of p).expand terms depth u).sub ((Context.of p).expand terms depth v)))
          rw [h, Linear.eval_const, Linear.eval_add] at this
          have key := this.trans (hd.add he)
          constructor <;> intro h0
          · simpa using (key.symm.sub h0)
          · simpa using (key.symm.sub h0)
      · cases h
    · cases h

theorem areChosen_sound {c : Nat} {d : Bool} (hc : p.den M c = .Boolean d) :
    ∀ {xs us vs : List Nat}, areChosen (Context.of p) c xs us vs = true →
      xs.map (p.den M) = (if d then us else vs).map (p.den M)
  | [], [], [], _ => by cases d <;> rfl
  | x :: xs, u :: us, v :: vs, h => by
    simp only [areChosen, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have ih := areChosen_sound hc h.2
    have hx : p.den M x = p.den M (if d then u else v) := by
      rcases h.1 with ⟨rfl, rfl⟩ | h
      · cases d <;> rfl
      · have hite := spec_node hp hM h
        simp only [List.map_cons, List.map_nil, hc] at hite
        generalize p.den M x = w at hite ⊢
        cases hite
        cases d <;> rfl
    cases d <;> simp_all

theorem isDistributed_sound {i c x y : Nat} (h : isDistributed (Context.of p) i c x y = true) :
    Op.Spec .ite [p.den M c, p.den M x, p.den M y] (p.den M i) := by
  unfold isDistributed at h
  split at h
  · next f xs g us k vs hi hx hy =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hbinds⟩, hsort⟩, hsx⟩, hsy⟩, hargs⟩ := h
    obtain ⟨d, hd⟩ := eq_boolean_of_typeof (p.typeof_den hM (show p.sortOf c = some .bool from hsort))
    obtain ⟨hi', hin⟩ := Array.getElem?_eq_some_iff.1 (show p.nodes[i]? = _ from hi)
    obtain ⟨hx', hxn⟩ := Array.getElem?_eq_some_iff.1 (show p.nodes[x]? = _ from hx)
    obtain ⟨hy', hyn⟩ := Array.getElem?_eq_some_iff.1 (show p.nodes[y]? = _ from hy)
    have hargs := areChosen_sound hp hM hd hargs
    have htype : __smtx_typeof_value (p.den M x) = __smtx_typeof_value (p.den M y) :=
      (p.typeof_den hM (show p.sortOf x = some .bool from hsx)).trans
        (p.typeof_den hM (show p.sortOf y = some .bool from hsy)).symm
    have hsame : p.den M i = if d = true then p.den M x else p.den M y := by
      cases d
      · refine den_congr hp (.refl M) hi' hy' (by rw [hin, hyn]) (by rw [hin]; exact hbinds) (.inl rfl) ?_
        rw [hin, hyn]; exact hargs
      · refine den_congr hp (.refl M) hi' hx' (by rw [hin, hxn]) (by rw [hin]; exact hbinds) (.inl rfl) ?_
        rw [hin, hxn]; exact hargs
    rw [hd, hsame]
    exact .ite htype
  · cases h

theorem isChoice_sound {i c x y : Nat} (h : isChoice (Context.of p) i c x y = true) :
    Op.Spec .ite [p.den M c, p.den M x, p.den M y] (p.den M i) := by
  unfold isChoice at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hsome, hsort⟩, h⟩ := h
  obtain ⟨s, hx⟩ := Option.isSome_iff_exists.1 hsome
  have htype : __smtx_typeof_value (p.den M x) = __smtx_typeof_value (p.den M y) :=
    (p.typeof_den hM (show p.sortOf x = some s from hx)).trans
      (p.typeof_den hM (show p.sortOf y = some s from hsort.symm.trans hx)).symm
  suffices ∃ d : Bool, p.den M c = .Boolean d ∧
      p.den M i = if d = true then p.den M x else p.den M y by
    obtain ⟨d, hd, hi⟩ := this
    rw [hd, hi]
    exact .ite htype
  split at h
  · next w k b l hi hy =>
    rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨m, u, hargs, hr⟩ := spec_read (spec_node hp hM hi)
    obtain ⟨m₂, u₂, hargs₂, hs⟩ := spec_read (spec_node hp hM hy)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs hargs₂
    split at h
    · next a l e hw =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hc⟩ := h
      obtain ⟨m', n, v, z, hargs', hw, hn⟩ := Cover.spec_write (spec_node hp hM hw)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs'
      obtain ⟨d, hd, hiff⟩ := isEquation_sound hp hM hc
      refine ⟨d, hd, ?_⟩
      rw [hw, SmtValue.Map.injEq] at hargs
      rw [hargs₂.1, SmtValue.Map.injEq] at hargs'
      rw [hargs.2, hargs'.2.1] at hiff
      rw [hr, ← hargs.1, hn, hs, hargs'.2.2, hargs'.1, ← hargs₂.2, hargs.2]
      by_cases huv : u = v
      · rw [ite_eq_left huv, ite_eq_left (hiff.2 huv)]
      · rw [ite_eq_right huv, ite_eq_right fun hd => huv (hiff.1 hd)]
    · next d u' v' hw =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hx⟩ := h
      obtain ⟨m₃, u₃, hargs₃, ht⟩ := spec_read (spec_node hp hM hx)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs₃
      have hite := spec_node hp hM hw
      simp only [List.map_cons, List.map_nil] at hite
      generalize hc : p.den M c = vc at hite
      generalize hw' : p.den M w = vw at hite
      cases hite with
      | @ite d _ _ _ =>
        refine ⟨d, rfl, ?_⟩
        rw [hargs.1, hargs₃.1, hargs₂.1] at hw'
        cases d
        · simp only [Bool.false_eq_true, ite_false, SmtValue.Map.injEq] at hw' ⊢
          rw [hr, hs, hw', ← hargs.2, ← hargs₂.2]
        · simp only [ite_true, SmtValue.Map.injEq] at hw' ⊢
          rw [hr, ht, hw', ← hargs.2, ← hargs₃.2]
    · cases h
  · cases h

/-! ## Steps -/

/-- A step keeps it true that the wires read the values. -/
theorem step_reads {inputs_ : BVExpr.Assignment}
    (hinputs : ∀ i, i < p.nodes.size → inputs_.get i = bitsOf (p.den M i))
    (hknown : (facts p).Holds (p.den M)) {b : Build}
    (h : b.Reads inputs_.toAIGAssignment (p.den M)) (s : Step) :
    (b.step (Context.of p) s).Reads inputs_.toAIGAssignment (p.den M) := by
  obtain ⟨g, done, fits⟩ := b
  cases s <;> dsimp only [Build.step]
  case node i =>
    split
    · exact h
    · next n hn =>
      have hspec := spec_node hp hM hn
      obtain ⟨hi, -⟩ := Array.getElem?_eq_some_iff.1 hn
      have hsort : (inputs g i ((Context.of p).sort i)).Reads inputs_.toAIGAssignment (p.den M i) :=
        inputs_reads inputs_ (hinputs i hi) fun s hs => p.typeof_den hM hs
      split
      · next args hargs =>
        refine Build.reads_extend h (circuit_reads hspec ?_ hsort)
        rw [List.forall₂_map_right_iff]
        exact (forall₂_of_mapM hargs).imp fun w a hw => h a w hw
      · exact Build.reads_extend h hsort
  case same i j why =>
    split
    · next hwhy =>
      refine Build.reads_extend h fun w hw => ?_
      rw [Why.sound hp hM hknown hwhy]
      exact h j w hw
    · exact h
  case choice i c x y =>
    split
    · next hc =>
      rw [Bool.or_eq_true] at hc
      split
      · next args hargs =>
        refine Build.reads_extend h
          (circuit_reads (hc.elim (isChoice_sound hp hM) (isDistributed_sound hp hM)) ?_ ?_)
        · rw [show [p.den M c, p.den M x, p.den M y] = [c, x, y].map (p.den M) from rfl,
            List.forall₂_map_right_iff]
          exact (forall₂_of_mapM hargs).imp fun w a hw => h a w hw
        · intro w hw; cases hw
      · exact h
    · exact h
  case constant i =>
    split
    · next isEquation x hx =>
      split
      · next hterms =>
        refine Build.reads_extend h (reads_here ?_)
        rw [Wires.Reads, AIG.denote_mkConstCached, comparison_sound hp hM hx,
          Linear.eval_of_isEmpty _ hterms]
        cases isEquation <;> simp [Bool.beq_eq_decide_eq]
      · exact h
    · exact h
  case known i =>
    split
    · next v hv =>
      refine Build.reads_extend h (reads_here ?_)
      rw [Wires.Reads, AIG.denote_mkConstCached]
      exact hknown.2 i v hv
    · exact h

/-- For some inputs, the wires of every node read its value, whatever the steps are. -/
theorem build_reads (hknown : (facts p).Holds (p.den M)) (steps : Array Step) :
    ∃ a, (build (Context.of p) steps).Reads a (p.den M) := by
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
