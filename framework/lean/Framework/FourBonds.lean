import Framework.CornerWords
import Framework.RankQuery

/-! Changing the two rectangular factors by paired coordinates realizes all four ordered edge types in the same saturated monoid. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace Holant.Framework.Incidence
open Matrix Rows

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
variable {X Y : Matrix D L ℂ} {G H : Matrix L L ℂ}

omit [Fintype D] [DecidableEq D] in
theorem conjugate (R : Matrix L L ℂ) (u : IsUnit R) :
    (X*R)*(Y*R⁻¹ᵀ)ᵀ=X*Yᵀ ∧ (X*R)*(X*R)ᵀ=block X (R*Rᵀ) X ∧
      (Y*R⁻¹ᵀ)*(Y*R⁻¹ᵀ)ᵀ=block Y (R*Rᵀ)⁻¹ Y := by
  rw [Matrix.transpose_mul Y,transpose_transpose,← Matrix.mul_assoc,
    Matrix.mul_assoc X R R⁻¹,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u),
    Matrix.mul_one]
  simp only [block,transpose_mul,Matrix.mul_inv_rev,transpose_nonsing_inv,Matrix.mul_assoc,
    and_self]

theorem four {S : Submonoid (Matrix D D ℂ)} (sat : Saturated S)
    (k : Yᵀ*X=1) (e : X*Yᵀ ∈ S) (et : (X*Yᵀ)ᵀ ∈ S)
    {C A : Matrix D D ℂ} (c : C ∈ S) (d : A ∈ S)
    (s : Cᵀ=C) (u : IsUnit (Yᵀ*C*Y)) (v : IsUnit (Xᵀ*A*X)) :
    ∃ R : Matrix L L ℂ, IsUnit R ∧ (X*R)*(Y*R⁻¹ᵀ)ᵀ=X*Yᵀ ∧
      ∀ i j, letter (X*R) (Y*R⁻¹ᵀ) i * (letter (X*R) (Y*R⁻¹ᵀ) j)ᵀ ∈ S := by
  rw [transpose_mul,transpose_transpose] at et
  have sy : (Yᵀ*C*Y)ᵀ=Yᵀ*C*Y := by
    rw [transpose_mul,transpose_mul,transpose_transpose,s,Matrix.mul_assoc]
  obtain ⟨R,h,z⟩ := Rank.unit_symmetric sy u
  obtain ⟨p,q,b⟩ := conjugate (X := X) (Y := Y) R z
  rw [h] at q b
  have m := S.mul_mem (S.mul_mem e c) et
  have n := S.mul_mem (S.mul_mem et d) e
  rw [cross] at m n
  refine ⟨R,z,p,?_⟩
  have w : Y*R⁻¹ᵀ*(X*R)ᵀ=Y*Xᵀ := by
    simpa only [transpose_mul,transpose_transpose] using congrArg Matrix.transpose p
  rintro (_|_) (_|_) <;> simp only [letter,Bool.false_eq_true,ite_false,ite_true,p,q,b,w]
  · exact m
  · exact e
  · exact et
  exact fourth k u v sat m n

end Holant.Framework.Incidence
