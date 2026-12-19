import Holant.SixExtract

/-! Purifications with the same Gram operator differ by a rectangular
isometry when the reference factor has a left inverse. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]

variable [DecidableEq I]

theorem schmidt {T : Matrix X I ℂ} {G : Matrix X Z ℂ}
    {B : Matrix I X ℂ} (hb : B * T = 1) (hg : G * Gᴴ = T * Tᴴ) :
    ∃ F : Frame Z I, G = T * F.columnsMatrixᵀ := by
  let C := B * G
  have hc : C * Cᴴ = 1 := by
    unfold C
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc B,hg,
      ← Matrix.mul_assoc,hb,Matrix.one_mul,← Matrix.conjTranspose_mul,hb,Matrix.conjTranspose_one]
  let F : Frame Z I :=
    { vec := fun i z => C i z
      orth := by
        intro i j
        rw [dotProduct_comm]
        simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,dotProduct,
          Pi.star_apply,eq_comm (a := i) (b := j)] using congrArg (fun A : Op I => A j i) hc }
  refine ⟨F,?_⟩
  change G = T * (B * G)
  rw [← Matrix.mul_assoc]
  have he : (T * B) * G = G := by
    have hh : ((T * B - 1) * G) * Gᴴ = 0 := by
      rw [Matrix.mul_assoc,hg,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_assoc,hb,
        Matrix.mul_one,Matrix.one_mul,sub_self,Matrix.zero_mul]
    rw [Matrix.mul_assoc] at hh
    simpa [Matrix.sub_mul,sub_eq_zero] using
      ((Matrix.mul_self_mul_conjTranspose_eq_zero _ _).mp hh)
  exact he.symm

end Holant.Six
