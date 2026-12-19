import Holant.ChannelFlagPower
import Holant.SharedMoves

/-! Transposing a channel conjugates the Kraus matrices, including
when the two active dimensions differ. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]
    {V : K → Matrix X Y ℂ} {W : L → Matrix Y Z ℂ}

namespace Passage

def bar (A : Matrix X Y ℂ) := (Aᴴ)ᵀ
def dual (V : K → Matrix X Y ℂ) := fun k => bar (V k)

omit [Fintype X] [Fintype Y] in
theorem bar_bar (A : Matrix X Y ℂ) : bar (bar A) = A := by
  ext; simp [bar]

omit [Fintype X] [Fintype Y] in
theorem bar_adj (A : Matrix X Y ℂ) : bar (Aᴴ) = (bar A)ᴴ := rfl

omit [Fintype X] [Fintype Z] in
theorem bar_mul (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ) :
    bar (A * B) = bar A * bar B := by
  rw [bar,Matrix.conjTranspose_mul,Matrix.transpose_mul]
  rfl

omit [Fintype X] [Fintype Y] [Fintype K] in
theorem adj_dual : adj (dual V) = dual (adj V) := rfl

omit [Fintype X] [Fintype Y] in
theorem choi_dual : choi (dual V) = (choi V)ᵀ := by
  ext
  simp [choi,dual,bar,mul_comm]

omit [Fintype X] in
theorem dual_apply (B : Op Y) : applyK (dual V) Bᵀ = (applyK V B)ᵀ := by
  have e (i) : ((V i)ᴴᵀ)ᴴ = (V i)ᵀ := by
    ext; simp
  simp only [applyK,Matrix.transpose_sum,dual,bar,Matrix.transpose_mul,e,Matrix.mul_assoc]

variable [DecidableEq X] [DecidableEq Y]
omit [DecidableEq X] [Fintype X] in
theorem dual_sigma : sigma (dual V) = (sigma V)ᵀ := by
  rw [sigma,sigma,← dual_apply,Matrix.transpose_one]

theorem dual_phi (B : Op Y) : phi (dual V) Bᵀ = (phi V B)ᵀ := by
  rw [phi_eq,phi_eq,dual_sigma,dual_apply]
  have e : root (sigma V)ᵀ = (root (sigma V))ᵀ := by
    rw [← powerAt_root (sigma_pos V).transpose,Filtration.Positive.power_transpose (sigma_pos V),powerAt_root (sigma_pos V)]
  rw [invGamma,invGamma,e,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv,Matrix.mul_assoc]

end Passage
end Holant.Channel
