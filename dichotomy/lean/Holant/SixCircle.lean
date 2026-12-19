import Holant.EmpiricalPhase
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Holant.SixExpansion

/-! Angles in turns, so the period lattice is the integer lattice. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Finset
open scoped Classical
variable {I J A B : Type}

open Channel Real

def circle (x : ℝ) := angleUnit (x * (2 * Real.pi))

theorem circle_star (x : ℝ) : star (circle x) * circle x = 1 := angleUnit_star _

theorem circle_ne (x : ℝ) : circle x ≠ 0 := Complex.exp_ne_zero _

theorem circle_zero : circle 0 = 1 := by simp [circle,angleUnit]

theorem circle_add (x y : ℝ) : circle (x+y) = circle x * circle y := by
  simp [circle,angleUnit,add_mul,Complex.exp_add]

theorem circle_neg (x : ℝ) : circle (-x) = star (circle x) := by
  apply mul_right_cancel₀ (circle_ne x)
  rw [← circle_add,neg_add_cancel,circle_zero,circle_star]

theorem circle_sub (x y : ℝ) : circle (x-y) = circle x * star (circle y) := by
  rw [sub_eq_add_neg,circle_add,circle_neg]

theorem circle_sum [Fintype I] (x : I → ℝ) : circle (∑ i,x i) = ∏ i,circle (x i) := by
  simp only [circle,angleUnit,Finset.sum_mul,Complex.ofReal_sum,Complex.exp_sum]

theorem circle_pow (n : ℕ) (x : ℝ) : circle (n • x) = circle x ^ n := by
  induction n with
  | zero => rw [zero_smul,circle_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,circle_add,ih,pow_succ]

theorem circle_eq_one (x : ℝ) : circle x = 1 ↔ ∃ n : ℤ, x = n := by
  have hn : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  rw [circle,angleUnit,Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc,
    mul_left_inj' hn,← Complex.ofReal_intCast,Complex.ofReal_inj]

theorem circle_surjective {u : ℂ} (hu : star u * u = 1) : ∃ x : ℝ, circle x = u := by
  have hm : ‖u‖ = 1 := by
    have he := congrArg norm hu
    rw [norm_mul,norm_star,norm_one] at he
    nlinarith [norm_nonneg u]
  have hp : 2 * Real.pi ≠ 0 := by positivity
  refine ⟨Complex.arg u / (2 * Real.pi),?_⟩
  rw [circle,angleUnit,div_mul_cancel₀ _ hp]
  simpa [hm] using Complex.norm_mul_exp_arg_mul_I u

end Holant.Six
