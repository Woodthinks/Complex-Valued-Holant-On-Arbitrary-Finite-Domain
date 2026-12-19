import Holant.ScalarBookCharacter
import Holant.QuadraticResidueUnit

/-! Unit calculations for the controlled sum of powered probe values. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.PhaseFlow
open Finset Pauli.Display
open scoped Classical

variable {B k : Type} [Fintype B] [Field k] (ν : Descent.Place k)
  (a : B → ℂ) {b₀ : B}

private def active : Finset B := univ.filter fun b => a b ≠ 0

theorem powered_probe_unit_of_parseval (n : ℕ) (hn : n ≠ 0)
    (heq : ∀ b, a b ≠ 0 → a b ^ n = a b₀ ^ n)
    (hsize : ∀ b, a b ≠ 0 → star (a b) * a b = star (a b₀) * a b₀)
    (ha : ν.A.valuation (a b₀) = 1)
    (hstar : ν.A.valuation (star (a b₀)) = 1)
    (hmass : ν.A.valuation (∑ b, star (a b) * a b) = 1) :
    ν.A.valuation (∑ b, a b ^ n) = 1 := by
  have hmassEq : (∑ b, star (a b) * a b) =
      ((active a).card : ℂ) * (star (a b₀) * a b₀) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun b => a b ≠ 0)]
    have hz : ∑ b ∈ univ.filter (fun b => ¬ a b ≠ 0), star (a b) * a b = 0 :=
      sum_eq_zero fun b hb => by simp [not_ne_iff.mp (mem_filter.mp hb).2]
    rw [hz,add_zero]
    change ∑ b ∈ active a, star (a b) * a b = _
    rw [sum_congr (s₂ := active a) rfl (fun b hb => hsize b (mem_filter.mp hb).2),
      sum_const,nsmul_eq_mul]
  have hnum : ν.A.valuation ((active a).card : ℂ) = 1 := by
    rwa [hmassEq,map_mul,map_mul,hstar,ha,mul_one,mul_one] at hmass
  have hpow : (∑ b, a b ^ n) = ((active a).card : ℂ) * a b₀ ^ n := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun b => a b ≠ 0)]
    have hz : ∑ b ∈ univ.filter (fun b => ¬ a b ≠ 0), a b ^ n = 0 :=
      sum_eq_zero fun b hb => by simp [not_ne_iff.mp (mem_filter.mp hb).2,hn]
    rw [hz,add_zero]
    change ∑ b ∈ active a, a b ^ n = _
    rw [sum_congr (s₂ := active a) rfl (fun b hb => heq b (mem_filter.mp hb).2),
      sum_const,nsmul_eq_mul]
  rw [hpow,map_mul,hnum,map_pow,ha,one_pow,mul_one]

theorem order_powered_probe_of_parseval {p : ℕ} [CharP k p] (hp : p.Prime) (hν : ν.Rational p)
    (phase : ℂ) (hphase : phase ≠ 0) (n : ℕ) (hn : n ≠ 0)
    (heq : ∀ b, a b ≠ 0 → a b ^ n = a b₀ ^ n)
    (hsize : ∀ b, a b ≠ 0 → star (a b) * a b = star (a b₀) * a b₀)
    (ha : ν.A.valuation (a b₀) = 1)
    (hstar : ν.A.valuation (star (a b₀)) = 1)
    (hmass : ν.A.valuation (∑ b, star (a b) * a b) = 1) :
    Character.order ν hp (∑ b, (phase * a b) ^ n) =
      (n : ℝ) * Character.order ν hp phase := by
  have hu := powered_probe_unit_of_parseval ν a n hn heq hsize ha hstar hmass
  have hnonzero : (∑ b, a b ^ n) ≠ 0 := by
    intro h
    rw [h,map_zero] at hu
    exact zero_ne_one hu
  simp_rw [mul_pow]
  rw [← mul_sum, (Character.order ν hp).mul (pow_ne_zero n hphase) hnonzero,
    (Character.order ν hp).pow hphase, (zero_order ν hp hν hnonzero).mpr hu,add_zero]

end Holant.PhaseFlow
