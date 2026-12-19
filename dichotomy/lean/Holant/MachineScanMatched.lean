import Holant.MachineScanSpecialize
import Holant.MachineTransportControl
import Holant.MachineScanSpectrum

/-! Trace projections for a pure purification of a matched cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Transport
open scoped Kronecker ComplexOrder MatrixOrder

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y]
  {F : Matrix (X × Y) Z ℂ} {G : Matrix Z (X × Y) ℂ}

omit [DecidableEq X] [DecidableEq Y] in
theorem ideal {c : ℂ} (hc : c ≠ 0) (g : G = c • Fᴴ) {A B : Channel.Op (X × Y)}
    (h : A * (F * G) = B * (F * G)) : A * F = B * F := by
  rw [g,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,smul_right_inj hc,
    ← sub_eq_zero,← Matrix.sub_mul,Matrix.mul_self_mul_conjTranspose_eq_zero,
    Matrix.sub_mul,sub_eq_zero] at h
  exact h

theorem matched (M : Blocks X Y) (e : M.rho = F * G)
    (faithful : ∀ A B : Channel.Op (X × Y), A * (F * G) = B * (F * G) → A * F = B * F) :
    Record F G (reciprocal M) (Transport.support M) (Pieces.normalized M.shared M.b) := by
  have p := (Transport.pieces M).projected
  constructor
  · rw [← e]
    exact one_side M
  · exact symm_condition p
  · intro i j
    obtain ⟨z,E,w⟩ := from_space M ((p (Matrix.single i j 1) _).mpr rfl).1
    refine ⟨z,Eᵀ,faithful _ _ ?_⟩
    rw [← e]
    exact w
  · intro i j
    apply Eq.symm
    apply (p _ _).mp
    refine ⟨?_,fun _ _ => rfl⟩
    rw [← e,sample]
    have h := right_test M.rho (Matrix.single i j 1)ᵀ 1
    rw [transpose_transpose,Change.contraction_id,Matrix.mul_one] at h
    change left _ * reciprocal M ∈ Transport.space M
    rw [h]
    exact Transport.normalized M _

end Holant.Oracle.Chart.Transfer
