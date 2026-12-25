import Eremos.Dom
import EremosProofs.Bits
import EremosProofs.Datatype
import EremosProofs.Itv
import EremosProofs.Span
import EremosProofs.Text
import EremosProofs.TextSet

/-!
# Domains are sound

`v ∈ d` says that the domain `d` allows Logos's value `v`. Each operation keeps
every value that it should.
-/

namespace Eremos

open Smtm

/-- The number that a Boolean stands for. -/
def bit (b : Bool) : Int := if b then 1 else 0

@[simp] theorem bit_true : bit true = 1 := rfl
@[simp] theorem bit_false : bit false = 0 := rfl

/-- The number that a value stands for. -/
def num? : SmtValue → Option Int
  | .Boolean b => some (bit b)
  | .Numeral n => some n
  | .Binary w n => if __smtx_typeof_value (.Binary w n) = .None then none else some n
  | _ => none

@[simp] theorem num?_boolean (b : Bool) : num? (.Boolean b) = some (bit b) := rfl
@[simp] theorem num?_numeral (n : Int) : num? (.Numeral n) = some n := rfl
theorem num?_wordValue {w n : Nat} (h : n < 2 ^ w) : num? (wordValue w n) = some (n : Int) := by
  simp only [num?, typeof_wordValue h]
  simp

/-- The values that stand for numbers are Booleans, integers and bit-vectors. -/
theorem num?_cases {v : SmtValue} {n : Int} (h : num? v = some n) :
    (∃ b, v = .Boolean b ∧ bit b = n) ∨ v = .Numeral n ∨
      ∃ k x : Nat, x < 2 ^ k ∧ v = wordValue k x ∧ (x : Int) = n := by
  unfold num? at h
  split at h
  · next b => exact .inl ⟨b, rfl, by simpa using h⟩
  · next m => exact .inr (.inl (by simpa using h))
  · next w m =>
    split at h
    · simp at h
    · next hT =>
      have : ∃ k, __smtx_typeof_value (.Binary w m) = .BitVec k := by
        simp only [__smtx_typeof_value, SmtEval.native_ite] at hT ⊢
        split at hT <;> simp_all
      obtain ⟨k, hk⟩ := this
      obtain ⟨x, hx, he⟩ := eq_wordValue_of_typeof hk
      refine .inr (.inr ⟨k, x, hx, he, ?_⟩)
      injection he with _ he
      rw [← he]; simpa using h
  · simp at h

/-- No constructor of a datatype builds a value that stands for a number. -/
theorem built?_of_num? {v : SmtValue} {n : Int} (h : num? v = some n) : built? v = none := by
  rcases num?_cases h with ⟨b, rfl, _⟩ | rfl | ⟨k, x, _, rfl, _⟩ <;>
    simp [built?, __smtx_apply_head_value, wordValue]

@[simp] theorem num?_text (s : Text) : num? (textValue s) = none := rfl
@[simp] theorem built?_text (s : Text) : built? (textValue s) = none := by
  simp [built?, textValue, __smtx_apply_head_value]

/-- Values of one type that stand for one number are equal. -/
theorem eq_of_num? {u v : SmtValue} {n : Int} (hu : num? u = some n) (hv : num? v = some n)
    (h : __smtx_typeof_value u = __smtx_typeof_value v) : u = v := by
  have hbool (b : Bool) : __smtx_typeof_value (.Boolean b) = .Bool := by simp [__smtx_typeof_value]
  have hint (n : Int) : __smtx_typeof_value (.Numeral n) = .Int := by simp [__smtx_typeof_value]
  rcases num?_cases hu with ⟨b, rfl, hb⟩ | rfl | ⟨k, x, hx, rfl, rfl⟩ <;>
    rcases num?_cases hv with ⟨c, rfl, hc⟩ | rfl | ⟨l, y, hy, rfl, he⟩
  · subst hb
    cases b <;> cases c <;> simp_all
  · simp [hbool, hint] at h
  · simp [hbool, typeof_wordValue hy] at h
  · simp [hbool, hint] at h
  · rfl
  · simp [hint, typeof_wordValue hy] at h
  · simp [hbool, typeof_wordValue hx] at h
  · simp [hint, typeof_wordValue hx] at h
  · rw [typeof_wordValue hx, typeof_wordValue hy, SmtType.BitVec.injEq] at h
    subst h
    rw [Int.natCast_inj.1 he]

namespace Dom

/-- The domain allows values that stand for the number `n`. -/
def Allows (d : Dom) (n : Int) : Prop :=
  match d with
  | any => True
  | num I b => n ∈ I ∧ b.Has n.toNat
  | oneOf _ _ | real _ | text _ => False

theorem allows_num {I : Itv} {b : Bits} {n : Int} :
    (num I b).Allows n ↔ n ∈ I ∧ b.Has n.toNat := Iff.rfl

theorem allows_itv {I : Itv} {n : Int} : (num I).Allows n ↔ n ∈ I :=
  ⟨(·.1), fun h => ⟨h, Bits.has_default _⟩⟩

theorem Allows.itv {d : Dom} {n : Int} (h : d.Allows n) : n ∈ d.itv := by
  cases d with
  | any => exact Itv.mem_top _
  | num => exact h.1
  | oneOf | real | text => exact h.elim

theorem Allows.bits {d : Dom} {n : Int} (h : d.Allows n) : d.bits.Has n.toNat := by
  cases d with
  | any => exact Bits.has_default _
  | num => exact h.2
  | oneOf | real | text => exact h.elim

instance : Membership SmtValue Dom where
  mem d v := match d with
    | any => True
    | num I b => ∃ n, num? v = some n ∧ n ∈ I ∧ b.Has n.toNat
    | oneOf _ s => ∃ c, built? v = some c ∧ s.testBit c = true
    | real S => ∃ x, v = .Real x ∧ x ∈ S
    | text S => ∃ s, v = textValue s ∧ S.has s = true

theorem mem_any (v : SmtValue) : v ∈ any := trivial

theorem mem_oneOf {v : SmtValue} {n s : Nat} :
    v ∈ oneOf n s ↔ ∃ c, built? v = some c ∧ s.testBit c = true := Iff.rfl

theorem not_mem_oneOf {v : SmtValue} {m : Int} (hv : num? v = some m) (n s : Nat) :
    v ∉ oneOf n s := by
  rintro ⟨c, hc, _⟩
  simp [built?_of_num? hv] at hc

theorem mem_real {v : SmtValue} {S : Span} : v ∈ real S ↔ ∃ x, v = .Real x ∧ x ∈ S := Iff.rfl

theorem mem_real_of {x : ℝ} {S : Span} (h : x ∈ S) : (.Real x : SmtValue) ∈ real S := ⟨x, rfl, h⟩

theorem mem_span {x : ℝ} {d : Dom} (h : (.Real x : SmtValue) ∈ d) : x ∈ d.span := by
  cases d with
  | real S =>
    obtain ⟨y, hy, h⟩ := h
    cases hy
    exact h
  | _ => exact Span.mem_top x

theorem not_mem_real {v : SmtValue} {m : Int} (hv : num? v = some m) (S : Span) : v ∉ real S := by
  rintro ⟨x, rfl, _⟩
  simp [num?] at hv

theorem mem_text {v : SmtValue} {S : TextSet} :
    v ∈ text S ↔ ∃ s, v = textValue s ∧ S.has s = true := Iff.rfl

theorem mem_text_of {s : Text} {S : TextSet} (h : S.has s = true) : textValue s ∈ text S :=
  ⟨s, rfl, h⟩

theorem not_mem_text {v : SmtValue} {m : Int} (hv : num? v = some m) (S : TextSet) :
    v ∉ text S := by
  rintro ⟨s, rfl, _⟩
  simp at hv

theorem has_of_mem_text {s : Text} {S : TextSet} (h : textValue s ∈ text S) : S.has s = true := by
  obtain ⟨t, ht, h⟩ := h
  rwa [textValue_inj ht]

theorem mem_num {v : SmtValue} {I : Itv} {b : Bits} :
    v ∈ num I b ↔ ∃ n, num? v = some n ∧ n ∈ I ∧ b.Has n.toNat := Iff.rfl

theorem mem_of_allows {v : SmtValue} {n : Int} (hv : num? v = some n) {d : Dom}
    (h : d.Allows n) : v ∈ d := by
  cases d with
  | any => trivial
  | num => exact ⟨n, hv, h⟩
  | oneOf | real | text => exact h.elim

theorem allows_of_mem {v : SmtValue} {n : Int} (hv : num? v = some n) {d : Dom} (h : v ∈ d) :
    d.Allows n := by
  cases d with
  | any => trivial
  | num =>
    obtain ⟨m, hm, h⟩ := h
    rw [hv, Option.some.injEq] at hm
    exact hm ▸ h
  | oneOf => exact not_mem_oneOf hv _ _ h
  | real => exact not_mem_real hv _ h
  | text => exact not_mem_text hv _ h

theorem mem_num_of {v : SmtValue} {n : Int} (hv : num? v = some n) {I : Itv} (h : n ∈ I) :
    v ∈ num I := mem_of_allows hv (allows_itv.2 h)

theorem mem_itv {v : SmtValue} {n : Int} (hv : num? v = some n) {d : Dom} (h : v ∈ d) :
    n ∈ d.itv := (allows_of_mem hv h).itv

theorem mem_bool {b c : Bool} : SmtValue.Boolean b ∈ bool c ↔ b = c := by
  cases b <;> cases c <;> simp [bool, mem_num, Itv.mem_point, Bits.has_default]

theorem mem_atLeast {x m : Int} : (.Numeral x : SmtValue) ∈ num (.atLeast m) ↔ m ≤ x := by
  simp [mem_num, Bits.has_default, Itv.mem_atLeast]

theorem mem_atMost {x m : Int} : (.Numeral x : SmtValue) ∈ num (.atMost m) ↔ x ≤ m := by
  simp [mem_num, Bits.has_default, Itv.mem_atMost]

theorem mem_meet {v : SmtValue} {d e : Dom} (hd : v ∈ d) (he : v ∈ e) : v ∈ d.meet e := by
  cases d with
  | any => exact he
  | num I b =>
    obtain ⟨n, hn, hI, hb⟩ := mem_num.1 hd
    cases e with
    | any => exact hd
    | num J c =>
      have := allows_of_mem hn he
      exact ⟨n, hn, Itv.mem_inter.2 ⟨hI, this.1⟩, Bits.has_meet hb this.2⟩
    | oneOf => exact absurd he (not_mem_oneOf hn _ _)
    | real => exact absurd he (not_mem_real hn _)
    | text => exact absurd he (not_mem_text hn _)
  | real S =>
    obtain ⟨x, rfl, hS⟩ := hd
    cases e with
    | any => exact mem_real_of hS
    | num => obtain ⟨n, hn, _⟩ := mem_num.1 he; simp [num?] at hn
    | oneOf => obtain ⟨c, hc, _⟩ := mem_oneOf.1 he; simp [built?, __smtx_apply_head_value] at hc
    | real T => exact mem_real_of (Span.mem_inter hS (mem_span he))
    | text => obtain ⟨_, h, _⟩ := mem_text.1 he; simp [textValue] at h
  | text S =>
    obtain ⟨s, rfl, hS⟩ := hd
    cases e with
    | any => exact mem_text_of hS
    | num => obtain ⟨n, hn, _⟩ := mem_num.1 he; simp at hn
    | oneOf => obtain ⟨c, hc, _⟩ := mem_oneOf.1 he; simp at hc
    | real => obtain ⟨_, h, _⟩ := mem_real.1 he; simp [textValue] at h
    | text T =>
      obtain ⟨U, hU, h⟩ := TextSet.has_inter hS (has_of_mem_text he)
      simp only [meet, hU]
      exact mem_text_of h
  | oneOf n s => cases e with
    | any => exact hd
    | num J c =>
      obtain ⟨n, hn, _⟩ := mem_num.1 he
      exact absurd hd (not_mem_oneOf hn _ _)
    | oneOf _ t =>
      obtain ⟨c, hc, hs⟩ := hd
      obtain ⟨c', hc', ht⟩ := he
      obtain rfl : c = c' := by simpa [hc] using hc'
      exact ⟨c, hc, by simp [hs, ht]⟩
    | real T =>
      obtain ⟨x, rfl, _⟩ := he
      obtain ⟨c, hc, _⟩ := mem_oneOf.1 hd
      simp [built?, __smtx_apply_head_value] at hc
    | text T =>
      obtain ⟨s, rfl, _⟩ := he
      obtain ⟨c, hc, _⟩ := mem_oneOf.1 hd
      simp at hc

theorem mem_join {v : SmtValue} {d e : Dom} (h : v ∈ d ∨ v ∈ e) : v ∈ d.join e := by
  cases d with
  | any => exact mem_any v
  | num I b => cases e with
    | num J c =>
      rcases h with h | h <;> obtain ⟨n, hn, hI, hb⟩ := mem_num.1 h
      · exact ⟨n, hn, Itv.mem_hull (.inl hI), Bits.has_join (.inl hb)⟩
      · exact ⟨n, hn, Itv.mem_hull (.inr hI), Bits.has_join (.inr hb)⟩
    | _ => exact mem_any v
  | oneOf n s => cases e with
    | oneOf _ t =>
      rcases h with ⟨c, hc, h⟩ | ⟨c, hc, h⟩ <;> exact ⟨c, hc, by simp [h]⟩
    | _ => exact mem_any v
  | real S => cases e with
    | real T =>
      rcases h with ⟨x, rfl, h⟩ | ⟨x, rfl, h⟩
      · exact mem_real_of (Span.mem_hull (.inl h))
      · exact mem_real_of (Span.mem_hull (.inr h))
    | _ => exact mem_any v
  | text S => cases e with
    | text T =>
      rcases h with ⟨s, rfl, h⟩ | ⟨s, rfl, h⟩
      · exact mem_text_of (TextSet.has_join (.inl h))
      · exact mem_text_of (TextSet.has_join (.inr h))
    | _ => exact mem_any v

theorem not_mem_of_isEmpty {v : SmtValue} {d : Dom} (h : d.isEmpty = true) : v ∉ d := by
  cases d with
  | any => simp [isEmpty] at h
  | num I b =>
    intro hv
    obtain ⟨n, _, hI, hb⟩ := mem_num.1 hv
    simp only [isEmpty, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Itv.not_mem_of_isEmpty h hI
    · exact Bits.not_has_of_isEmpty h hb
  | oneOf n s =>
    rintro ⟨c, _, hs⟩
    simp only [isEmpty, beq_iff_eq] at h
    simp [h] at hs
  | real S =>
    rintro ⟨x, _, hx⟩
    exact Span.not_mem_of_isEmpty h hx
  | text => simp [isEmpty] at h

theorem num?_of_point? {v : SmtValue} {d : Dom} {n : Int} (hv : v ∈ d) (h : d.point? = some n) :
    num? v = some n := by
  cases d with
  | any => simp [point?] at h
  | num I b =>
    obtain ⟨m, hm, hI, _⟩ := mem_num.1 hv
    rw [hm, Itv.eq_of_point? hI h]
  | oneOf | real | text => simp [point?] at h

theorem eq_of_text? {v : SmtValue} {d : Dom} {s : Text} (hv : v ∈ d) (h : d.text? = some s) :
    v = textValue s := by
  unfold text? at h
  split at h
  · obtain ⟨t, rfl, ht⟩ := hv
    rw [TextSet.has_only.1 ht, Option.some.inj h]
  · cases h

/-- Values of one type are equal if their domains have the same single value. -/
theorem eq_of_samePoint {u v : SmtValue} {d e : Dom} (h : d.samePoint e = true) (hu : u ∈ d)
    (hv : v ∈ e) (ht : __smtx_typeof_value u = __smtx_typeof_value v) : u = v := by
  unfold samePoint at h
  split at h
  · rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h.1
    exact eq_of_num? (num?_of_point? hu hn) (num?_of_point? hv (h.2.symm.trans hn)) ht
  · rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h.1
    obtain ⟨x, rfl, hx⟩ := hu
    obtain ⟨y, rfl, hy⟩ := hv
    rw [Span.eq_of_point? hx hq, Span.eq_of_point? hy (h.2 ▸ hq)]
  · rw [eq_of_text? hu rfl, eq_of_text? hv rfl, beq_iff_eq.1 h]
  · cases h

theorem mem_without {v : SmtValue} {d : Dom} {n : Int} (hv : v ∈ d) (h : num? v ≠ some n) :
    v ∈ d.without n := by
  cases d with
  | any => exact mem_any v
  | num I b =>
    obtain ⟨m, hm, hI, _⟩ := mem_num.1 hv
    exact mem_num_of hm (Itv.mem_without hI fun hmn => h (hmn ▸ hm))
  | oneOf | real | text => exact hv

theorem mem_complement {v : SmtValue} {within d : Dom} (hw : v ∈ within) (h : v ∉ d) :
    v ∈ within.complement d := by
  unfold complement
  split
  · next I b J c =>
    obtain ⟨n, hn, hI, hb⟩ := mem_num.1 hw
    have hor : ¬ n ∈ J ∨ ¬ c.Has n.toNat := by
      by_contra hc
      simp only [not_or, not_not] at hc
      exact h ⟨n, hn, hc⟩
    dsimp only
    have habove (hlo : (J.lo.all fun l => I.lo.any (l ≤ ·)) = true) : ∀ l, J.lo = some l → l ≤ n := by
      intro l hl
      simp only [hl, Option.all_some, Option.any_eq_true, decide_eq_true_eq] at hlo
      obtain ⟨m, hm, hlm⟩ := hlo
      exact hlm.trans (hI.1 m hm)
    have hbelow (hhi : (J.hi.all fun h => I.hi.any (· ≤ h)) = true) : ∀ u, J.hi = some u → n ≤ u := by
      intro u hu
      simp only [hu, Option.all_some, Option.any_eq_true, decide_eq_true_eq] at hhi
      obtain ⟨m, hm, hmu⟩ := hhi
      exact (hI.2 m hm).trans hmu
    -- A bit that is not as `d` says is among those that `d` adds.
    have hbit (hc : ¬ c.Has n.toNat) : ∃ k,
        ((Bits.diff c.ones b.ones).testBit k = true ∧ n.toNat.testBit k = false) ∨
        ((Bits.diff c.zeros b.zeros).testBit k = true ∧ n.toNat.testBit k = true) := by
      simp only [Bits.Has, not_forall] at hc
      obtain ⟨k, hk⟩ := hc
      have := hb k
      refine ⟨k, ?_⟩
      simp only [Bits.testBit_diff]
      cases h1 : c.ones.testBit k <;> cases h2 : c.zeros.testBit k <;>
        cases h3 : b.ones.testBit k <;> cases h4 : b.zeros.testBit k <;>
        cases h5 : n.toNat.testBit k <;> simp_all
    generalize Bits.diff c.ones b.ones = ones at hbit ⊢
    generalize Bits.diff c.zeros b.zeros = zeros at hbit ⊢
    split
    · next hz =>
      obtain ⟨rfl, rfl⟩ := hz
      have hJ : ¬ n ∈ J := hor.resolve_right fun hc => by simpa using hbit hc
      simp only [Itv.mem_def, not_and_or, not_forall, not_le] at hJ
      split
      · next hlo =>
        rcases hJ with ⟨l, hl, hln⟩ | ⟨u, hu, hun⟩
        · exact absurd (habove hlo l hl) (by omega)
        · simp only [hu]
          exact mem_num_of hn (Itv.mem_atLeast.2 (by omega))
      · split
        · next hhi =>
          rcases hJ with ⟨l, hl, hln⟩ | ⟨u, hu, hun⟩
          · simp only [hl]
            exact mem_num_of hn (Itv.mem_atMost.2 (by omega))
          · exact absurd (hbelow hhi u hu) (by omega)
        · exact mem_any v
    · split
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨⟨hlo, hhi⟩, hand⟩, hpow⟩ := hcond
        have hJ : n ∈ J := Itv.mem_def.2 ⟨habove hlo, hbelow hhi⟩
        obtain ⟨k, hk⟩ := hbit (hor.resolve_left fun h => h hJ)
        generalize (ones ||| zeros).log2 = m at hpow
        have hor (j : Nat) := congrArg (·.testBit j) hpow
        have hand (j : Nat) := congrArg (·.testBit j) hand
        simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          at hor hand
        obtain rfl : m = k := by
          have := hor k
          rcases hk with hk | hk <;> simpa [hk.1] using this
        refine ⟨n, hn, Itv.mem_top n, fun j => ?_⟩
        have h1 := hor j; have h2 := hand j
        by_cases hj : m = j
        · subst hj
          rcases hk with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp_all
        · simp only [hj, decide_false, Bool.or_eq_false_iff] at h1
          simp [h1.1, h1.2]
      · exact mem_any v
  · next n s _ t =>
    obtain ⟨c, hc, hs⟩ := hw
    refine ⟨c, hc, ?_⟩
    have : t.testBit c = false := by
      by_contra ht
      exact h ⟨c, hc, by simpa using ht⟩
    simp [hs, this]
  · next S T =>
    obtain ⟨x, rfl, hx⟩ := hw
    have h : ¬ x ∈ T := fun hT => h (mem_real_of hT)
    split
    · next hlo =>
      have hlo : ∀ l, T.lo = some l → l.Below x := fun l hl => by
        rw [hl, Option.all_some] at hlo
        simpa using Span.of_within hlo hx
      split
      · next u hu =>
        refine mem_real_of (Span.mem_lower (Limit.below_opposite fun hux => h ⟨hlo, ?_⟩))
        rintro _ hu'
        rw [hu, Option.some.injEq] at hu'
        exact hu' ▸ hux
      · next hu => exact absurd ⟨hlo, by simp [hu]⟩ h
    · split
      · next hhi =>
        have hhi : ∀ u, T.hi = some u → u.Above x := fun u hu => by
          rw [hu, Option.all_some] at hhi
          simpa using Span.of_within hhi hx
        split
        · next l hl =>
          refine mem_real_of (Span.mem_upper (Limit.above_opposite fun hlx => h ⟨?_, hhi⟩))
          rintro _ hl'
          rw [hl, Option.some.injEq] at hl'
          exact hl' ▸ hlx
        · next hl => exact absurd ⟨by simp [hl], hhi⟩ h
      · exact mem_any _
  · next S T =>
    obtain ⟨s, rfl, _⟩ := hw
    have h : ¬ T.has s = true := fun hT => h (mem_text_of hT)
    split
    · exact mem_text_of (TextSet.has_except.2 fun h' => h (TextSet.has_only.2 (by simpa using h')))
    · refine mem_text_of (TextSet.has_only.2 ?_)
      simpa using fun h' => h (TextSet.has_except.2 h')
    · exact absurd (TextSet.has_top s) h
    · exact mem_any _
  · exact mem_any v

theorem allows_reduce {d : Dom} {n : Int} (h : d.Allows n) : d.reduce.Allows n := by
  unfold reduce
  split
  · next l u b =>
    dsimp only
    split
    · trivial
    · next hw =>
      obtain ⟨hI, hb⟩ := h
      rw [Itv.mem_mk] at hI
      have hl := hI.1 l rfl
      have hu := hI.2 u rfl
      have hlt : n.toNat < 2 ^ b.zeros.log2 := by omega
      have := Bits.has_between hlt (lo := l.toNat) (hi := u.toNat) (by omega) (by omega)
        b.zeros.log2 hb
      refine ⟨Itv.mem_mk.2 ⟨?_, ?_⟩, this⟩
      · have := Bits.ones_le this
        simp only [Option.some.injEq, forall_eq']; omega
      · have := Bits.le_of_zeros this hlt
        simp only [Option.some.injEq, forall_eq']; omega
  · trivial

theorem mem_reduce {v : SmtValue} {d : Dom} (h : v ∈ d) : v ∈ d.reduce := by
  cases d with
  | any => exact h
  | num I b =>
    obtain ⟨n, hn, h⟩ := mem_num.1 h
    exact mem_of_allows hn (allows_reduce h)
  | oneOf | real | text => exact mem_any v

end Dom

end Eremos
