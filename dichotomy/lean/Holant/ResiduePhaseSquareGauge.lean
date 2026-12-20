import Holant.ClassicalRouteIntegralSlice

/-! The bridge at the exit slot uses inverse transpose in the retyped basis. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix

variable {A B J K : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Field J] [Field K] (e : A ≃ B)

theorem map_retained_square (θ : J →+* K)
    (M : Matrix A B J) (back : Matrix A A J) (U : Matrix A A K)
    (V W : Matrix B B K) (pair : Matrix A B K)
    (g : V * W = 1 ∧ W * V = 1)
    (h : M.submatrix id e * back = 1 ∧ back * M.submatrix id e = 1)
    (rel : ∃ c : K,c ≠ 0 ∧ M.map θ = c • (U * pair * Vᵀ)) :
    let R := (M.submatrix id e).map θ
    let Gback := (Vᵀ).submatrix e e
    let G := (Wᵀ).submatrix e e
    Gback * G = 1 ∧ G * Gback = 1 ∧
      R * back.map θ = 1 ∧ back.map θ * R = 1 ∧
      ∃ c : K,c ≠ 0 ∧ R = c • (U * (pair.submatrix id e) * Gback) := by
  dsimp only
  obtain ⟨c,hc,q⟩ := rel
  refine ⟨?_,?_,?_,?_,c,hc,?_⟩
  · rw [Matrix.submatrix_mul_equiv,← Matrix.transpose_mul,g.2,
      Matrix.transpose_one,Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv,← Matrix.transpose_mul,g.1,
      Matrix.transpose_one,Matrix.submatrix_one_equiv]
  · simpa only [Matrix.map_mul,Matrix.map_one _ (map_zero θ) (map_one θ)] using congrArg
      (fun X : Matrix A A J => X.map θ) h.1
  · simpa only [Matrix.map_mul,Matrix.map_one _ (map_zero θ) (map_one θ)] using congrArg
      (fun X : Matrix A A J => X.map θ) h.2
  · change (M.map θ).submatrix id e = _
    rw [q]
    have eq : (U * pair).submatrix id e = U * pair.submatrix id e := by
      ext a b
      simp only [Matrix.submatrix_apply,Matrix.mul_apply,id_eq]
    rw [← eq,Matrix.submatrix_mul_equiv]
    rfl

end Holant.Oracle.Chart.Transfer
