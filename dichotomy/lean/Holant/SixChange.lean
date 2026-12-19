import Holant.SixPeriod

/-! Functional calculus in different weight frames. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Gauge Channel.Corners Channel.Mixing Interpolation Matrix Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {S : Set (Op I)}
    {U : Rot I} {p : I → ℂ} {x : I → ℝ}

theorem intertwine (U V : Rot I) (p q : I → ℂ) :
    rotateDiagonal U p = rotateDiagonal V q ↔
      Matrix.diagonal p * (U.valᴴ * V.val) = (U.valᴴ * V.val) * Matrix.diagonal q := by
  simp only [rotateDiagonal,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]
  constructor
  · intro h
    have e := congrArg (fun M => U.valᴴ * M * V.val) h
    simp only [← Matrix.mul_assoc,rot_left,Matrix.one_mul] at e
    simpa only [Matrix.mul_assoc,rot_left,Matrix.mul_one] using e
  intro h
  have e := congrArg (fun M => U.val * M * V.valᴴ) h
  simp only [← Matrix.mul_assoc,rot_right,Matrix.one_mul] at e
  simpa only [Matrix.mul_assoc,rot_right,Matrix.mul_one] using e

theorem change_gate {V : Rot I} {y : I → ℝ} (he : realRotate U x = realRotate V y) :
    angleGate U x = angleGate V y := by
  apply (intertwine _ _ _ _).mpr
  have h := (intertwine _ _ _ _).mp he
  ext i j
  have hc := congrArg (fun M => M i j) h
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at hc ⊢
  by_cases hd : (U.valᴴ * V.val) i j = 0
  · rw [hd,zero_mul,mul_zero]
  rw [mul_comm] at hc
  rw [Function.comp_apply,Function.comp_apply,Complex.ofReal_inj.mp (mul_left_cancel₀ hd hc),mul_comm]

end Holant.Six
