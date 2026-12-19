import Holant.MachineStackControl
import Holant.ClassicalLinked

/-!
# Removing the filter on the distinguished slot

The first marginal in the Pauli window is scalar. The square root
inserted by the structural construction acts trivially on the matrix
index, so the computed projector uses just the original physical frame.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Transport

open Matrix Channel Oracle.Chart
open scoped Kronecker ComplexOrder MatrixOrder

variable {X : Type} [Fintype X] [DecidableEq X]
  {H H' : Op X}

theorem root_scalar {M : Op X} (hm : M.PosDef)
    (he : M = (Fintype.card X : ℂ)⁻¹ • (1 : Op X)) : ∃ a : ℂ, root M = a • (1 : Op X) := by
  let r := (Fintype.card X : ℝ)⁻¹
  have p : 0 ≤ r := by unfold r; positivity
  let a := (Real.sqrt r : ℂ)
  have ha : 0 ≤ a := Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
  have q : a * a = (Fintype.card X : ℂ)⁻¹ := by
    unfold a
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt p]
    simp [r]
  refine ⟨a,?_⟩
  rw [root,CFC.sqrt_eq_iff _ _ hm.posSemidef.nonneg (smul_nonneg ha zero_le_one),
    Matrix.smul_mul,Matrix.one_mul,smul_smul,q]
  exact he.symm

theorem scalar_left (h : H' * H = 1) {c : ℂ} (hc : H = c • (1 : Op X)) (U V : Op X) :
    Stack.action (U * H) (H' * V) = Stack.action U V := by
  rw [hc,Matrix.mul_smul,Matrix.mul_one] at h ⊢
  rw [Stack.action,Stack.action,Matrix.smul_kronecker,← Matrix.kronecker_smul,
    ← Matrix.transpose_smul,← Matrix.smul_mul,h,Matrix.one_mul]

theorem scalar_right (h : H' * H = 1) {c : ℂ} (hc : H = c • (1 : Op X)) (U V : Op X) :
    Stack.action (H' * V) (U * H) = Stack.action V U := by
  rw [hc,Matrix.mul_smul,Matrix.mul_one] at h ⊢
  rw [Stack.action,Stack.action,Matrix.transpose_smul,Matrix.kronecker_smul,
    ← Matrix.smul_kronecker,← Matrix.smul_mul,h,Matrix.one_mul]

theorem scaled_full {Y : Type} [Fintype Y] {M : Blocks X Y} {R : Op (X × Y)}
    {c : ℂ} (hc : c ≠ 0) (h : M.rho = c • R) (hp : IsUnit (left R)) :
    (left M.rho).PosDef := by
  apply (left_pos M.rho_pos).posDef_iff_isUnit.mpr
  rw [h,left_smul]
  obtain ⟨N,hn⟩ := isUnit_iff_exists_inv.mp hp
  exact isUnit_iff_exists_inv.mpr ⟨c⁻¹ • N,by
    rw [Matrix.smul_mul,Matrix.mul_smul,hn,smul_smul,mul_inv_cancel₀ hc,one_smul]⟩

end Holant.Pauli.Transport
