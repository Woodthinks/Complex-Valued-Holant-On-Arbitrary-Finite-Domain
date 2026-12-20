import Holant.ChannelExpansion

/-! Supported spectral powers commute with finite coordinate equivalences. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel
open Matrix
open scoped Classical MatrixOrder ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem powerAt_submatrix_equiv {R : Op X} (positive : R.PosSemidef)
    (e : Y ≃ X) (t : ℝ) :
    (powerAt positive t).submatrix e e = powerAt (positive.submatrix e) t := by
  let U := (1 : Op X).submatrix e id
  have iso : Uᴴ * U = 1 := by
    unfold U
    rw [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one,Matrix.submatrix_mul_equiv,
      Matrix.one_mul,Matrix.submatrix_id_id]
  have coordinates (M : Op X) : expand U M = M.submatrix e e := by
    unfold U expand
    rw [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one,
      ← Matrix.submatrix_id_id M,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.one_mul,Matrix.mul_one,Matrix.submatrix_id_id]
  calc
    (powerAt positive t).submatrix e e = expand U (powerAt positive t) := (coordinates _).symm
    _ = powerAt (positive.submatrix e) t :=
      (powerAt_expand (positive.submatrix e) positive iso (coordinates R) t).symm

end Holant.Channel
