import Holant.MachineRouteBridgeGauge

/-! Independent physical slot renumberings preserve the same pair
matrix and its two projective endpoint gauges. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Transfer
open Matrix
open scoped Classical

variable {A B A' B' K : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Field K]
  (first : A' ≃ A) (second : B' ≃ B)

theorem projective_pair_reindex (M Q : Matrix A B K) (U : Matrix A A K) (V : Matrix B B K)
    (c : K) (eq : M = c • (U * Q * Vᵀ)) :
    M.submatrix first second = c •
      (U.submatrix first first * Q.submatrix first second * (V.submatrix second second)ᵀ) := by
  rw [eq]
  have hV : (V.submatrix second second)ᵀ = (Vᵀ).submatrix second second := by
    ext a b
    rfl
  rw [hV,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  ext a b
  rfl

theorem projective_inverse_reindex (U V : Matrix A A K)
    (left : U * V = 1) (right : V * U = 1) :
    U.submatrix first first * V.submatrix first first = 1 ∧
      V.submatrix first first * U.submatrix first first = 1 := by
  constructor
  · rw [Matrix.submatrix_mul_equiv,left,Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv,right,Matrix.submatrix_one_equiv]

/-- Normalizing the physical pair only changes the projective scalar. -/
theorem projective_pair_normalize (M Q : Matrix A B K)
    (U : Matrix A A K) (V : Matrix B B K) (c k : K) (hk : k ≠ 0)
    (eq : M = c • (U * Q * Vᵀ)) :
    M = (c * k) • (U * (k⁻¹ • Q) * Vᵀ) := by
  rw [eq,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  congr 1
  field_simp [hk]

/-- Align a rectangular weighted pair without changing its endpoint
unit factors. -/
theorem weighted_pair_align (M Q : Matrix A B K) (U : Matrix A A K) (V : Matrix B B K)
    (align : A ≃ B) (c : K) (eq : M = c • (U * Q * V)) :
    M.submatrix id align = c •
      (U * Q.submatrix id align * V.submatrix align align) := by
  rw [eq]
  change c • ((U * Q * V).submatrix id align) = _
  rw [Matrix.submatrix_mul _ _ id align align align.bijective,
    Matrix.submatrix_mul _ _ id id align Function.bijective_id,Matrix.submatrix_id_id]

end Holant.Oracle.Transfer
