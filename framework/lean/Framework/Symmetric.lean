import Framework.LeastRank
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Symmetric matrices over the complex numbers, including singular
matrices with isotropic image. No positivity is used. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
noncomputable section
namespace Holant.Framework.Rank
open Matrix LinearMap
variable {D : Type} [Fintype D] [DecidableEq D] {A : Matrix D D ℂ}

theorem quadratic (s : Aᵀ=A) :
    QuadraticMap.associated A.toBilin'.toQuadraticMap = A.toBilin' :=
  QuadraticMap.associated_left_inverse ℂ
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr (show A.IsSymm from s)).eq

theorem unit_symmetric (s : Aᵀ=A) (u : IsUnit A) :
    ∃ L : Matrix D D ℂ, L * Lᵀ = A ∧ IsUnit L := by
  have aux (B : Matrix D D ℂ) (h : Bᵀ=B) (v : IsUnit B) :
      (QuadraticMap.associated B.toBilin'.toQuadraticMap).SeparatingLeft := by
    rw [quadratic h]
    exact (BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mp v).ne_zero).1
  obtain ⟨f⟩ := QuadraticForm.equivalent_of_isAlgClosed _ _
    (aux A s u) (aux 1 transpose_one isUnit_one)
  let M := f.toLinearEquiv.toLinearMap
  have eq : (1 : Matrix D D ℂ).toBilin'.toQuadraticMap.comp M =
      A.toBilin'.toQuadraticMap := by
    ext x
    exact f.map_app x
  let L := (LinearMap.toMatrix' M)ᵀ
  have e : L*Lᵀ=A := by
    have z := congrArg QuadraticForm.toMatrix' eq
    rw [QuadraticForm.toMatrix'_comp] at z
    have q (B : Matrix D D ℂ) (h : Bᵀ=B) :
        QuadraticForm.toMatrix' B.toBilin'.toQuadraticMap = B := by
      change BilinForm.toMatrix' (QuadraticMap.associated B.toBilin'.toQuadraticMap) = B
      rw [quadratic h]
      exact Matrix.toBilin'.symm_apply_apply B
    rw [q _ transpose_one,q _ s,mul_one] at z
    unfold L
    rw [transpose_transpose]
    exact z
  refine ⟨L,e,Rows.full_rank ?_⟩
  rw [← Matrix.rank_of_isUnit _ u,← e]
  exact rank_mul_le_left _ _

omit [DecidableEq D] in
theorem symmetric (s : Aᵀ=A) :
    ∃ H : Matrix D (Fin A.rank) ℂ, H*Hᵀ=A ∧ ∃ P, P*H=(1 : Matrix (Fin A.rank) _ ℂ) := by
  obtain ⟨X,Y,P,Q,e,p,_⟩ := factor A
  let B := P*A*Pᵀ
  have sb : Bᵀ=B := by
    unfold B
    rw [transpose_mul,transpose_transpose,transpose_mul,s,Matrix.mul_assoc]
  have a : X*P*A=A := by
    calc X*P*A = X*P*(X*Yᵀ) := congrArg (X*P*·) e
         _ = A := by rw [← Matrix.mul_assoc,Matrix.mul_assoc X P,p,Matrix.mul_one,← e]
  have b : X*B*Xᵀ=A := by
    unfold B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,a,Matrix.mul_assoc]
    simpa only [transpose_mul,s] using congrArg Matrix.transpose a
  have u : IsUnit B := by
    apply Rows.full_rank
    rw [Fintype.card_fin]
    exact (congrArg Matrix.rank b.symm).le.trans
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  obtain ⟨L,l,v⟩ := unit_symmetric sb u
  refine ⟨X*L,?_,L⁻¹*P,?_⟩
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X,l,b]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc _ P,p,mul_one,
      Matrix.nonsing_inv_mul L ((Matrix.isUnit_iff_isUnit_det _).mp v)]

end Holant.Framework.Rank
