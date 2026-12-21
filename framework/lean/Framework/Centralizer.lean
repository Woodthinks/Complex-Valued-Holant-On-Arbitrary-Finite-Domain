import Framework.Forms

/-! The centralizer acts transitively on nonsingular symmetric solutions with a fixed adjoint. The square root is obtained from the characteristic polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Forms
open Matrix

variable {D : Type} [Fintype D] [DecidableEq D]
variable {B C A X : Mat D} {L : Set (Mat D)}

def Central (L : Set (Mat D)) (A : Mat D) :=
  IsUnit A ∧ ∀ X ∈ L, A*X=X*A

theorem relative (h : Metric B) (g : Metric C) :
    IsUnit (B⁻¹*C) ∧ (B⁻¹*C)ᵀ*B=B*(B⁻¹*C) := by
  refine ⟨(isUnit_nonsing_inv_iff.mpr h.unit).mul g.unit,?_⟩
  rw [transpose_mul,transpose_nonsing_inv,h.symm,g.symm,← Matrix.mul_assoc B,
    right h.unit,Matrix.mul_assoc,inv h.unit,Matrix.one_mul,Matrix.mul_one]

theorem commutes (h : Metric B) (g : Metric C) (e : adj B X=adj C X) :
    B⁻¹*C*X=X*(B⁻¹*C) := by
  apply h.unit.mul_left_cancel
  calc
    _ = C*X := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,right h.unit,Matrix.one_mul]
    _ = (adj B X)ᵀ*C := by rw [e,g.self]
    _ = (adj B X)ᵀ*(B*(B⁻¹*C)) := by
      rw [← Matrix.mul_assoc B,right h.unit,Matrix.one_mul]
    _ = _ := by rw [← Matrix.mul_assoc,h.self,Matrix.mul_assoc]

theorem transitive (h : Metric B) (g : Metric C) (e : ∀ X ∈ L, adj B X=adj C X) :
    ∃ S : Mat D, Central L S ∧ pull B S=C := by
  obtain ⟨u,t⟩ := relative h g
  obtain ⟨S,p,m,q,c⟩ := Roots.square t u
  refine ⟨S,⟨m,fun X a => c X (commutes h g (e X a))⟩,?_⟩
  rw [pull,q,Matrix.mul_assoc,p,← Matrix.mul_assoc,right h.unit,Matrix.one_mul]

theorem common (h : Metric B) (v : IsUnit A)
    (e : X*A=A*X) (j : adj B X*A=A*adj B X) : adj (pull B A) X=adj B X := by
  rw [(h.transported v).equation,pull,← Matrix.mul_assoc Xᵀ,← Matrix.mul_assoc Xᵀ,
    show Xᵀ*Aᵀ=Aᵀ*Xᵀ by rw [← transpose_mul,← transpose_mul,e],
    Matrix.mul_assoc Aᵀ Xᵀ,← h.rule]
  simp only [Matrix.mul_assoc,j]

end Holant.Framework.Forms
