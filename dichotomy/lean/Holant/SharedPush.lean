import Holant.SharedApplied

/-! The one-position conditional expectation as a return-valued linear map. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


theorem contraction_left [DecidableEq X] (R : Op (X × Y)) (D : Op Y) :
    contraction R Dᵀ = left (R * ((1 : Op X) ⊗ₖ D)) := by
  ext i j
  simp [contraction,left,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  rw [Finset.sum_comm]

variable [DecidableEq X]

def push (R : Op (X × Y)) : Op Y →ₗ[ℂ] Op X where
  toFun D := contraction R Dᵀ * (left R)⁻¹
  map_add' D E := by
    rw [contraction_left,contraction_left,contraction_left,Matrix.kronecker_add,
      Matrix.mul_add]
    have he (P Q : Op (X × Y)) : left (P + Q) = left P + left Q := by
      ext; simp [left,Finset.sum_add_distrib]
    rw [he,Matrix.add_mul]
  map_smul' c D := by
    rw [RingHom.id_apply,contraction_left,contraction_left,Matrix.kronecker_smul,
      Matrix.mul_smul,left_smul,Matrix.smul_mul]

theorem push_left {R : Op (X × Y)} (h : (left R).PosDef) (D : Op Y) :
    push R D * left R = contraction R Dᵀ := by
  change _ * (left R)⁻¹ * _ = _
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit),
    Matrix.mul_one]

theorem push_one [DecidableEq Y] {R : Op (X × Y)} (h : (left R).PosDef) :
    push R 1 = 1 := by
  apply h.isUnit.mul_right_cancel
  rw [push_left h,contraction_left,Matrix.one_kronecker_one,Matrix.mul_one,Matrix.one_mul]

theorem powerAt_inverse {R : Op X} (hr : R.PosDef) :
    powerAt hr.posSemidef (-1) = R⁻¹ := by
  apply hr.isUnit.mul_right_cancel
  have he := powerAt_mul hr.posSemidef (-1) 1
  rw [neg_add_cancel,powerAt_zero hr,powerAt_one] at he
  rw [he,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hr.isUnit)]

end Holant.Channel
