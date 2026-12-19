import Holant.SixTrace
import Holant.ChannelExpandTrace

/-! The marginal on the first input and the entire second copy
is a Gram matrix of a rectangular flattening. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Cook.Directed Matrix Channel Channel.Register Channel.Mixing Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y Z K : Type}


def flat (M : Op (X × Y)) : Matrix (X × Y × Y) X ℂ :=
  Matrix.of fun p x => M (x,p.2.1) (p.1,p.2.2)

variable [Fintype X] [Fintype Y] {P : Placement C D X} {Q : Placement C D Y}

theorem Rules.split_test {R : Rules C D} (h : R.tests) (hp : R.powers)
    {M : Op (X × Y)} (hm : M ∈ R.atPort (P.pair Q)) :
    Passes (flat M * (flat M)ᴴ) := by
  have hd := R.density hm
  rw [Rules.dual_pair] at hd
  have hf := R.trace (R.move (Rules.first_order P Q) hd)
  have he : left ((outer M).submatrix (Rules.firstOut X Y) (Rules.firstOut X Y)) =
      flat M * (flat M)ᴴ := by
    ext p q
    rw [Matrix.mul_apply]
    rfl
  rw [he] at hf
  exact R.positive_test h hp hf (Matrix.posSemidef_self_mul_conjTranspose _)

omit [Fintype Y] in
theorem split_bend [DecidableEq X] (L : Op X →ₗ[ℂ] Op X) :
    let T := flat (shuffle (matrixAt pack L))
    T * Tᴴ = splitJoint (bend L) := by
  rw [← diagramMatrix_bend]
  ext p q
  rw [Matrix.mul_apply]
  rfl

variable {A : Type} [Fintype A] {B : Type} [Fintype B]

omit [Fintype X] [Fintype Y] in
theorem flat_expand (U : Matrix X A ℂ) (V : Matrix Y B ℂ) (M : Op (A × B)) :
    flat (expand (U ⊗ₖ V) M) = ((Uᴴ)ᵀ ⊗ₖ paired V V) * flat M * Uᵀ := by
  ext ⟨x,y,z⟩ i
  simp only [flat,paired,Channel.expand,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.transpose_apply,Finset.sum_mul]
  conv => lhs; rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.transpose_apply,Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [star_mul]
  ring

end Holant.Six
