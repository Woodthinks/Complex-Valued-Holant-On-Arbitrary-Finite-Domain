import Holant.ClassicalRange

/-! The image of a positive marginal is the span of all columns of
vectors in the joint support. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def supportedSlices (P : Op (X × Y)) : Set (X → ℂ) :=
  {w | ∃ v ∈ LinearMap.range P.mulVecLin, ∃ y : Y, w = fun x => v (x,y)}

theorem left_range_slices {P : Op (X × Y)} (positive : P.PosSemidef) :
    LinearMap.range (left P).mulVecLin = Submodule.span ℂ (supportedSlices P) := by
  apply le_antisymm
  · obtain ⟨K,rfl⟩ := exists_choi positive
    let A : Matrix (X × Y) (X × Y) ℂ := Matrix.of fun p k => K k p.1 p.2
    let F : Matrix X (Y × (X × Y)) ℂ := Matrix.of fun x p => K p.2 x p.1
    have joint : choi K = A * Aᴴ := by
      ext p q
      simp [choi,A,Matrix.mul_apply,Matrix.conjTranspose_apply]
    have marginal : left (choi K) = F * Fᴴ := by
      ext x y
      simp [left,choi,F,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
    rw [marginal,gram_image]
    rintro _ ⟨w,rfl⟩
    have action : F *ᵥ w = ∑ p : Y × (X × Y),w p • (fun x => K p.2 x p.1) := by
      funext x
      simp [F,Matrix.mulVec,dotProduct,mul_comm]
    rw [Matrix.mulVecLin_apply,action]
    apply Submodule.sum_mem
    intro p _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨fun q => K p.2 q.1 q.2,?_,p.1,rfl⟩
    rw [joint,gram_image]
    refine ⟨Pi.single p.2 1,?_⟩
    funext q
    simp [A]
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,y,rfl⟩
    exact range_column positive hv y

end Holant.Pauli.Change
