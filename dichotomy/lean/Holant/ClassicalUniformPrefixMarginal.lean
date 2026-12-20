import Holant.ChannelExpandTrace
import Holant.ChannelCompression

/-! A positive joint matrix is supported on the support of either of its
physical marginals.  This version keeps the right-hand factor in the
ordinary, rather than conjugate, coordinates. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem right_support_expand {R : Op (X × Y)} {P : Op Y}
    (positive : R.PosSemidef) (hermitian : Pᴴ = P)
    (fixes : P * right R = right R) :
    expand ((1 : Op X) ⊗ₖ P) R = R := by
  obtain ⟨V,rfl⟩ := exists_choi positive
  have rightHermitian : (right (choi V))ᴴ = right (choi V) :=
    (right_pos (choi_pos V)).isHermitian
  have fixesRight : right (choi V) * P = right (choi V) := by
    have h := congrArg Matrix.conjTranspose fixes
    simpa only [Matrix.conjTranspose_mul,hermitian,rightHermitian] using h
  have fixesTranspose : Pᵀ * sigma (adj V) = sigma (adj V) := by
    have h := congrArg Matrix.transpose fixesRight
    simpa only [Matrix.transpose_mul,right_choi,sigma] using h
  have transposeHermitian : (Pᵀ)ᴴ = Pᵀ := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,hermitian]
  have family : embed (1 : Op X) Pᵀ V = V := by
    funext k
    have h := congrArg Matrix.conjTranspose (projection_kraus (adj V) Pᵀ fixesTranspose k)
    simpa only [adj,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      transposeHermitian,embed,Matrix.one_mul] using h
  have result := expand_choi (1 : Op X) Pᵀ V
  simpa only [transposeHermitian,Matrix.transpose_transpose,family] using result

omit [DecidableEq Z] in
/-- Compression into an isometric coordinate system for the marginal
support restores the complete joint matrix, including cross terms. -/
theorem right_support_compress {R : Op (X × Y)} (V : Matrix Y Z ℂ)
    (positive : R.PosSemidef)
    (fixes : (V * Vᴴ) * right R = right R) :
    expand ((1 : Op X) ⊗ₖ V)
      (expand (((1 : Op X) ⊗ₖ V)ᴴ) R) = R := by
  have hermitian : (V * Vᴴ)ᴴ = V * Vᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rw [expand_comp,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  exact right_support_expand positive hermitian fixes

end Holant.Channel
