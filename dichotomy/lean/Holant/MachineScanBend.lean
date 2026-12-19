import Holant.MachineScanPrimal

/-! Moving a wire from the output side to the input side transposes
the change of coordinates on that wire. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Purify
open Matrix Channel Pauli
open scoped Kronecker

variable {X Y Z R I K : Type} [Fintype X] [DecidableEq X] [Fintype I] [CommRing K]


variable {X' Y' Z' : Type} [Fintype X'] [Fintype Y] [Fintype Y'] [Fintype Z] [Fintype Z']

def bend (P : Matrix (X × Y) Z K) : Matrix X (Y × Z) K :=
  Matrix.of fun i j => P (i,j.1) j.2

omit [Fintype X'] [Fintype Y'] [Fintype Z] [Fintype Z'] [DecidableEq X] in
theorem bend_left (A : Matrix X' X K) (B : Matrix Y' Y K)
    (M : Matrix (X × Y) Z K) (i : X') (j : Y') (k : Z) :
    bend ((A ⊗ₖ B) * M) i (j,k) = ∑ x, ∑ y, (A i x * M (x,y) k) * B j y := by
  simp only [bend,Matrix.of_apply,Matrix.mul_apply,Matrix.kronecker_apply,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

omit [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X] in
theorem bend_action (A : Matrix X' X K) (B : Matrix Y' Y K)
    (M : Matrix (X × Y) Z K) (C : Matrix Z Z' K) :
    bend ((A ⊗ₖ B) * M * C) = A * bend M * (Bᵀ ⊗ₖ C) := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  ext i ⟨j,k⟩
  rw [bend_left,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [bend,Matrix.of_apply,Matrix.kronecker_apply,Matrix.transpose_apply]
  ac_rfl

end Holant.Oracle.Chart.Purify
