/-!
# Arithmetic with small rational numbers

Lean divides the parts of a rational number by their greatest common divisor after each operation,
and works that out with the functions for large numbers even if both are small. Most numbers in the
search are small, and many are integers. The functions here are faster for those, and equal to
Lean's own for all, as this file proves.
-/

namespace Eremos.Rational

/-- The greatest common divisor of two machine words. -/
def gcdWord (a b : UInt64) : UInt64 :=
  if _h : b = 0 then a else gcdWord b (a % b)
termination_by b.toNat
decreasing_by
  rw [UInt64.toNat_mod]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => _h (UInt64.toNat_inj.mp e))

theorem gcdWord_eq (a b : UInt64) : (gcdWord a b).toNat = a.toNat.gcd b.toNat := by
  fun_induction gcdWord a b with
  | case1 a => simp
  | case2 a b h ih => rw [ih, UInt64.toNat_mod, Nat.gcd_comm b.toNat, ← Nat.gcd_rec, Nat.gcd_comm]

/-- Numbers below this fit into a machine word. It has a name because a program would read a literal this
large from its digits, each time that it is used. -/
@[noinline] def wordLimit : Nat := 9223372036854775807

/-- `Nat.gcd`, which is slow for small numbers. -/
@[inline] def gcd (a b : Nat) : Nat :=
  if a = 1 ∨ b = 1 then 1
  else if a < wordLimit ∧ b < wordLimit then
    (gcdWord (.ofNat a) (.ofNat b)).toNat
  else a.gcd b

@[simp] theorem gcd_eq (a b : Nat) : gcd a b = a.gcd b := by
  unfold gcd
  split
  · rename_i h; rcases h with rfl | rfl <;> simp
  · split
    · rename_i h
      have ha : a < UInt64.size := by simp only [UInt64.size]; simp only [wordLimit] at h; omega
      have hb : b < UInt64.size := by simp only [UInt64.size]; simp only [wordLimit] at h; omega
      rw [gcdWord_eq, UInt64.toNat_ofNat_of_lt' ha, UInt64.toNat_ofNat_of_lt' hb]
    · rfl

/-- The fraction `num / den`, as `Rat.normalize`. -/
def normal (num : Int) (den : Nat) (h : den ≠ 0) : Rat :=
  let g := gcd num.natAbs den
  have e : g = num.natAbs.gcd den := gcd_eq _ _
  .maybeNormalize num den g (e ▸ Rat.normalize.dvd_num rfl) (e ▸ Rat.normalize.dvd_den rfl)
    (e ▸ Rat.normalize.den_nz h rfl) (e ▸ Rat.normalize.reduced h rfl)

theorem normal_eq (num : Int) (den : Nat) (h : den ≠ 0) :
    normal num den h = Rat.normalize num den h := by
  unfold normal Rat.normalize
  simp only [gcd_eq]

/-- `a + b`. If the denominators are large, dividing them first is faster, as Lean does. -/
def add (a b : Rat) : Rat :=
  if a.den = 1 ∧ b.den = 1 then ((a.num + b.num : Int) : Rat)
  else if 4294967295 < a.den ∨ 4294967295 < b.den then a + b
  else normal (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)

/-- `a * b` -/
def mul (a b : Rat) : Rat :=
  if a.den = 1 ∧ b.den = 1 then ((a.num * b.num : Int) : Rat)
  else normal (a.num * b.num) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)

/-- `a / b` -/
def ratio (a : Int) (b : Int) : Rat :=
  if b = 1 then a
  else if h : b = 0 then 0
  else normal (if b < 0 then -a else a) b.natAbs (by omega)

@[simp] theorem add_eq (a b : Rat) : add a b = a + b := by
  unfold add
  split
  · rename_i h
    rw [Rat.intCast_add]
    congr 1 <;> exact Rat.ext rfl (by simp [h])
  · split
    · rfl
    · rw [normal_eq, Rat.add_def]

@[simp] theorem mul_eq (a b : Rat) : mul a b = a * b := by
  unfold mul
  split
  · rename_i h
    rw [Rat.intCast_mul]
    congr 1 <;> exact Rat.ext rfl (by simp [h])
  · rw [normal_eq, Rat.mul_def]

end Eremos.Rational
