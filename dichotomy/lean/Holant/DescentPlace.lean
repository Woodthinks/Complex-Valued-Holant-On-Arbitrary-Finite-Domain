import Holant.ChannelFlagSmithOpposite
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-!
# A single multiplicative section over the rational exponents

We normalize the order of the residue characteristic to one. For
complex algebraic numbers it suffices to use real powers of that
positive integer. No choice of incompatible roots is involved.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent

open Finset
open scoped Classical
variable {k : Type} [Field k]

structure Place (k : Type) [Field k] where
  A : ValuationSubring ℂ
  reduce : A →+* k
  vanish : ∀ a ∈ IsLocalRing.maximalIdeal A, reduce a = 0

def power (p : ℕ) (q : ℚ) := Complex.exp (q * Complex.log p)

variable {p : ℕ}

theorem power_ne (p : ℕ) (q : ℚ) : power p q ≠ 0 := Complex.exp_ne_zero _

theorem power_zero (p : ℕ) : power p 0 = 1 := by simp [power]

theorem power_one (hp : p ≠ 0) : power p 1 = p := by
  simpa only [power,Rat.cast_one,one_mul] using Complex.exp_log (Nat.cast_ne_zero (R := ℂ).mpr hp)

theorem power_add (p : ℕ) (q r : ℚ) : power p (q+r) = power p q * power p r := by
  simp only [power,Rat.cast_add,add_mul,Complex.exp_add]

theorem power_sub (p : ℕ) (q r : ℚ) : power p (q-r) = power p q / power p r := by
  simp only [power,Rat.cast_sub,sub_mul,Complex.exp_sub]

theorem power_mul (p : ℕ) (n : ℕ) (q : ℚ) :
    power p (n * q) = power p q ^ n := by
  rw [power,power,Rat.cast_mul,Rat.cast_natCast,mul_assoc,Complex.exp_nat_mul]

theorem power_int (hp : p ≠ 0) (n : ℤ) : power p n = (p : ℂ) ^ n := by
  rw [power,Rat.cast_intCast,Complex.exp_int_mul,Complex.exp_log (Nat.cast_ne_zero.mpr hp)]

theorem power_alg (hp : p ≠ 0) (q : ℚ) : IsAlgebraic ℚ (power p q) := by
  apply IsAlgebraic.of_pow q.den_pos
  rw [← power_mul,Rat.den_mul_eq_num,power_int hp]
  simpa using (isAlgebraic_algebraMap (A := ℂ) ((p : ℚ) ^ q.num))

namespace Place
variable (v : Place k)

theorem vanishes_iff (a : v.A) :
    v.reduce a = 0 ↔ v.A.valuation (a : ℂ) < 1 := by
  rw [← v.A.valuation_lt_one_iff]
  refine ⟨fun h => ?_,v.vanish a⟩
  change ¬ IsUnit a
  intro hu
  exact (hu.map v.reduce).ne_zero h

theorem unit_iff (a : v.A) :
    v.reduce a ≠ 0 ↔ v.A.valuation (a : ℂ) = 1 := by
  rw [Ne,v.vanishes_iff,not_lt]
  exact ⟨fun h => le_antisymm ((v.A.valuation_le_one_iff _).mpr a.property) h,fun h => h.ge⟩

variable [CharP k p]

theorem prime_lt : v.A.valuation (p : ℂ) < 1 := by
  have he : v.reduce (p : v.A) = 0 := by rw [map_natCast,CharP.cast_eq_zero k p]
  simpa using (v.vanishes_iff _).mp he

theorem power_lt_one (hp : p ≠ 0) {q : ℚ} (hq : 0 < q) :
    v.A.valuation (power p q) < 1 := by
  have key : v.A.valuation (power p q) ^ q.den < 1 := by
    rw [← map_pow,← power_mul,Rat.den_mul_eq_num,power_int hp,map_zpow₀]
    have hn : 0 < q.num := Rat.num_pos.mpr hq
    rw [← Int.toNat_of_nonneg hn.le,zpow_natCast]
    exact pow_lt_one₀ zero_le v.prime_lt (by omega)
  by_contra! he
  exact key.not_ge (one_le_pow₀ he)

theorem power_strict (hp : p ≠ 0) :
    StrictAnti (fun q => v.A.valuation (power p q)) := by
  intro a b h
  have he := v.power_lt_one hp (sub_pos.mpr h)
  rw [power_sub,map_div₀] at he
  exact (div_lt_one₀ (show 0 < v.A.valuation (power p a) from
    pos_of_ne_zero ((map_ne_zero _).mpr (power_ne _ _)))).mp he

end Place
end Holant.Descent
