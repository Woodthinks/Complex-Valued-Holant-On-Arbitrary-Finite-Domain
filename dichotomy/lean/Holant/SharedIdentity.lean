import Holant.SharedCorrection
import Holant.SharedLog

/-!
# A shared logarithm from one support projection

The logarithm assigned to the first bundle is the defect of additivity
of the two marginal logarithms on the joint state. The matrix identity
also holds at joint states with nontrivial kernel.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y I : Type} [Fintype X] [Fintype Y]

namespace Blocks
variable (M : Blocks X Y)

theorem log_weights (i : Fin M.n) (b : M.B i) (c : M.C i) (a : M.A i) :
    logarithm (M.leftWeight ⟨i,a,b⟩) + logarithm (M.rightWeight ⟨i,a,c⟩) -
      logarithm (M.factor ⟨i,a,b⟩) = logarithm (M.eigenvalue ⟨i,b,c⟩) := by
  have he : M.leftWeight ⟨i,a,b⟩ * M.rightWeight ⟨i,a,c⟩ =
      M.eigenvalue ⟨i,b,c⟩ * M.factor ⟨i,a,b⟩ := by
    simp only [leftWeight,rightWeight,eigenvalue,factor]
    ring
  have h := mul_ne_zero (M.eigenvalue_ne ⟨i,b,c⟩) (M.factor_ne ⟨i,a,b⟩)
  rw [← he] at h
  rw [← logarithm_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),he,
    logarithm_mul (M.eigenvalue_ne _) (M.factor_ne _),add_sub_cancel_right]

variable [DecidableEq X] [DecidableEq Y]

def gap (R : Op (X × Y)) (B : Op X) :=
  supportedLog (left R) ⊗ₖ (1 : Op Y) + (1 : Op X) ⊗ₖ supportedLog (right R) -
    supportedLog B ⊗ₖ (1 : Op Y)

theorem gap_pair (i : Fin M.n) (b : M.B i) (c : M.C i) (a d : M.A i) :
    gap M.rho M.correction * M.pair i b c a d =
      logarithm (M.eigenvalue ⟨i,b,c⟩) • M.pair i b c a d := by
  rw [gap,log_frame (left_pos M.rho_pos) _ _ M.left_rho,
    log_frame (right_pos M.rho_pos) _ _ M.right_rho,
    log_frame M.correction_psd M.L M.factor rfl,Matrix.sub_mul,Matrix.add_mul,
    ← M.log_weights i b c a,sub_smul,add_smul]
  simp only [pair,← Matrix.mul_kronecker_mul,Matrix.one_mul,Frame.diagonal_mul,
    Matrix.smul_kronecker,Matrix.kronecker_smul,Function.comp_apply]

theorem gap_mode (t : M.BC) :
    gap M.rho M.correction * M.spectrum.unit t t =
      logarithm (M.eigenvalue t) • M.spectrum.unit t t := by
  rcases t with ⟨i,b,c⟩
  rw [M.eigenunit]
  simp only [Matrix.mul_sum,Matrix.mul_smul,M.gap_pair,Finset.smul_sum,smul_smul,mul_comm]

theorem logarithm_identity :
    gap M.rho M.correction * M.rho = supportedLog M.rho * M.rho := by
  rw [log_frame M.rho_pos _ _ M.spectral]
  have e (t : M.BC) :
      gap M.rho M.correction * M.spectrum.unit t t =
        M.spectrum.diagonal (logarithm ∘ M.eigenvalue) * M.spectrum.unit t t := by
    rw [M.gap_mode,M.spectrum.diagonal_mul]
    rfl
  conv_lhs => rhs; rw [M.spectral,Frame.diagonal]
  conv_rhs => rhs; rw [M.spectral,Frame.diagonal]
  simp only [Matrix.mul_sum,Matrix.mul_smul,e]

end Blocks

variable [DecidableEq X] [DecidableEq Y]

theorem Matched.logarithms {R : Op (X × Y)} (h : Matched R) (hr : R.PosSemidef)
    (hx : (left R).PosDef) :
    let B := left (((1 : Op X) ⊗ₖ right R) * powerAt hr 0)
    B.PosDef ∧ Commute B (left R) ∧ Blocks.gap R B * R = supportedLog R * R := by
  obtain ⟨M,rfl⟩ := h
  dsimp only
  rw [M.correction_eq]
  exact ⟨M.correction_pd hx,M.correction_commutes,M.logarithm_identity⟩

end Holant.Channel
