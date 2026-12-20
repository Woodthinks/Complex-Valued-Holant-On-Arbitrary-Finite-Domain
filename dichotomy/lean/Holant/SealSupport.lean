import Holant.ChannelSupport
import Holant.ManyNorm

/-! The support of a one-side partial Gram matrix acts identically
on that side of the original matrix. This also works in rank zero. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many.Seal
open Matrix Channel
open scoped Kronecker MatrixOrder ComplexOrder
variable {D : Type} [Fintype D] [DecidableEq D]

variable (M : Channel.Op (D × D))

theorem fix_left_of_partial (P : Channel.Op D) (hp : P * left (M * Mᴴ) = left (M * Mᴴ)) :
    (P ⊗ₖ (1 : Channel.Op D)) * M = M := by
  have eq : ((P - 1) ⊗ₖ (1 : Channel.Op D)) =
      (P ⊗ₖ (1 : Channel.Op D)) - 1 := by
    rw [← Matrix.one_kronecker_one (m := D) (n := D) (α := ℂ)]
    ext i j
    exact sub_mul _ _ _
  apply sub_eq_zero.mp
  change (P ⊗ₖ (1 : Channel.Op D)) * M - M = 0
  rw [← sub_one_mul,← eq]
  let A := (P - 1) ⊗ₖ (1 : Channel.Op D)
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A M]
  change trace (Channel.expand A (M * Mᴴ)) = 0
  rw [← left_trace, left_expand _ (by rw [Matrix.conjTranspose_one, Matrix.one_mul]),
    Channel.expand, Matrix.sub_mul, Matrix.one_mul, hp, sub_self,
    Matrix.zero_mul, Matrix.trace_zero]

theorem left_fix (hp : (left (M * Mᴴ)).PosSemidef) :
    (powerAt hp 0 ⊗ₖ (1 : Channel.Op D)) * M = M :=
  fix_left_of_partial M _ (powerAt_support hp).fixed

theorem right_fix (hq : (left (Mᴴ * M)).PosSemidef) :
    M * (powerAt hq 0 ⊗ₖ (1 : Channel.Op D)) = M := by
  have e := fix_left_of_partial Mᴴ (powerAt hq 0)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact (powerAt_support hq).fixed)
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,(powerAt_support hq).hermitian]
    using congrArg Matrix.conjTranspose e

end Holant.Many.Seal
