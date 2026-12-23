import Cpc.SmtModel
import Eremos.Dom
import EremosProofs.Itv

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

/-- The number that a Boolean or an integer stands for. -/
def num? : SmtValue → Option Int
  | .Boolean b => some (bit b)
  | .Numeral n => some n
  | _ => none

@[simp] theorem num?_boolean (b : Bool) : num? (.Boolean b) = some (bit b) := rfl
@[simp] theorem num?_numeral (n : Int) : num? (.Numeral n) = some n := rfl

/-- Values of one type that stand for one number are equal. -/
theorem eq_of_num? {u v : SmtValue} {n : Int} (hu : num? u = some n) (hv : num? v = some n)
    (h : __smtx_typeof_value u = __smtx_typeof_value v) : u = v := by
  cases u <;> simp [num?] at hu <;> cases v <;> simp [num?] at hv <;>
    simp [__smtx_typeof_value] at h
  · next b c => subst hu; cases b <;> cases c <;> simp_all
  · simp_all

namespace Dom

instance : Membership SmtValue Dom where
  mem d v := match d with
    | any => True
    | num I => ∃ n, num? v = some n ∧ n ∈ I

theorem mem_any (v : SmtValue) : v ∈ any := trivial

theorem mem_num {v : SmtValue} {I : Itv} : v ∈ num I ↔ ∃ n, num? v = some n ∧ n ∈ I := Iff.rfl

theorem mem_num_of {v : SmtValue} {n : Int} (hv : num? v = some n) {I : Itv} (h : n ∈ I) :
    v ∈ num I := ⟨n, hv, h⟩

theorem mem_itv {v : SmtValue} {n : Int} (hv : num? v = some n) {d : Dom} (h : v ∈ d) :
    n ∈ d.itv := by
  cases d with
  | any => exact Itv.mem_top _
  | num I =>
    obtain ⟨m, hm, h⟩ := mem_num.1 h
    rw [hv, Option.some.injEq] at hm
    exact hm ▸ h

theorem mem_bool {b c : Bool} : SmtValue.Boolean b ∈ bool c ↔ b = c := by
  cases b <;> cases c <;> simp [bool, mem_num, Itv.mem_point]

theorem mem_meet {v : SmtValue} {d e : Dom} (hd : v ∈ d) (he : v ∈ e) : v ∈ d.meet e := by
  cases d with
  | any => exact he
  | num I => cases e with
    | any => exact hd
    | num J =>
      obtain ⟨n, hn, hI⟩ := mem_num.1 hd
      obtain ⟨m, hm, hJ⟩ := mem_num.1 he
      rw [hn, Option.some.injEq] at hm
      exact mem_num_of hn (Itv.mem_inter.2 ⟨hI, hm ▸ hJ⟩)

theorem mem_join {v : SmtValue} {d e : Dom} (h : v ∈ d ∨ v ∈ e) : v ∈ d.join e := by
  cases d with
  | any => exact mem_any v
  | num I => cases e with
    | any => exact mem_any v
    | num J =>
      rcases h with h | h <;> obtain ⟨n, hn, h⟩ := mem_num.1 h
      · exact mem_num_of hn (Itv.mem_hull (.inl h))
      · exact mem_num_of hn (Itv.mem_hull (.inr h))

theorem not_mem_of_isEmpty {v : SmtValue} {d : Dom} (h : d.isEmpty = true) : v ∉ d := by
  cases d with
  | any => simp [isEmpty] at h
  | num I =>
    intro hv
    obtain ⟨n, _, hn⟩ := mem_num.1 hv
    exact Itv.not_mem_of_isEmpty h hn

theorem num?_of_point? {v : SmtValue} {d : Dom} {n : Int} (hv : v ∈ d) (h : d.point? = some n) :
    num? v = some n := by
  cases d with
  | any => simp [point?] at h
  | num I =>
    obtain ⟨m, hm, hI⟩ := mem_num.1 hv
    rw [hm, Itv.eq_of_point? hI h]

theorem mem_without {v : SmtValue} {d : Dom} {n : Int} (hv : v ∈ d) (h : num? v ≠ some n) :
    v ∈ d.without n := by
  cases d with
  | any => exact mem_any v
  | num I =>
    obtain ⟨m, hm, hI⟩ := mem_num.1 hv
    exact mem_num_of hm (Itv.mem_without hI fun hmn => h (hmn ▸ hm))

theorem mem_complement {v : SmtValue} {within d : Dom} (hw : v ∈ within) (h : v ∉ d) :
    v ∈ within.complement d := by
  unfold complement
  split
  · next I J =>
    obtain ⟨n, hn, hI⟩ := mem_num.1 hw
    have hJ : ¬ n ∈ J := fun hJ => h (mem_num_of hn hJ)
    simp only [Itv.mem_def, not_and_or, not_forall, not_le] at hI hJ
    split
    · next hlo =>
      have hlo : ∀ l, J.lo = some l → l ≤ n := by
        intro l hl
        simp only [hl, Option.all_some, Option.any_eq_true, decide_eq_true_eq] at hlo
        obtain ⟨m, hm, hlm⟩ := hlo
        exact hlm.trans (hI.1 m hm)
      rcases hJ with ⟨l, hl, hln⟩ | ⟨u, hu, hun⟩
      · exact absurd (hlo l hl) (by omega)
      · simp only [hu]
        exact mem_num_of hn (Itv.mem_atLeast.2 (by omega))
    · split
      · next hhi =>
        have hhi : ∀ u, J.hi = some u → n ≤ u := by
          intro u hu
          simp only [hu, Option.all_some, Option.any_eq_true, decide_eq_true_eq] at hhi
          obtain ⟨m, hm, hmu⟩ := hhi
          exact (hI.2 m hm).trans hmu
        rcases hJ with ⟨l, hl, hln⟩ | ⟨u, hu, hun⟩
        · simp only [hl]
          exact mem_num_of hn (Itv.mem_atMost.2 (by omega))
        · exact absurd (hhi u hu) (by omega)
      · exact mem_any v
  · exact mem_any v

end Dom

end Eremos
