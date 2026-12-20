import Holant.ClassicalComplete
import Holant.ClassicalUniformCenterScalarFold

/-! Passing from local histories to a physical sector only requires
one maximal center. Positive weights do not affect the resulting
support, including when the same vertex occurs several times. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {I X : Type} [Fintype X]

private theorem kernel_of_sum {M : I → Op X} (s : Finset I)
    (pos : ∀ i ∈ s,(M i).PosSemidef) {j : I} (hj : j ∈ s)
    (B : Op X) (eq : (∑ i ∈ s,M i) * B = 0) : M j * B = 0 := by
  have le : M j ≤ ∑ i ∈ s,M i := Finset.single_le_sum (fun i hi => (pos i hi).nonneg) hj
  ext a b
  let col : X → ℂ := fun x => B x b
  have vanish : (∑ i ∈ s,M i) *ᵥ col = 0 := by
    funext x
    exact congrArg (fun T : Op X => T x b) eq
  have term : M j *ᵥ col = 0 := by
    apply (pos j hj).dotProduct_mulVec_zero_iff.mp
    apply le_antisymm _ ((pos j hj).dotProduct_mulVec_nonneg col)
    have h := (sub_nonneg.mpr le).posSemidef.dotProduct_mulVec_nonneg col
    rwa [Matrix.sub_mulVec,vanish,dotProduct_sub,dotProduct_zero,zero_sub,neg_nonneg] at h
  exact congrFun term a

theorem sum_support_of_maximal {M : I → Op X} (s : Finset I)
    (pos : ∀ i ∈ s,(M i).PosSemidef)
    {P : Op X} (fix : ∀ i ∈ s,P * M i = M i)
    {j : I} (hj : j ∈ s) (top : SupportOf (M j) P) :
    SupportOf (∑ i ∈ s,M i) P where
  hermitian := top.hermitian
  fixed := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fix
  kernel B zero := top.kernel B (kernel_of_sum s pos hj B zero)

theorem sum_support_of_hit [DecidableEq X] {M : I → Op X} (s : Finset I)
    (pos : ∀ i ∈ s,(M i).PosSemidef)
    {P : Op X} (fix : ∀ i ∈ s,P * M i = M i)
    {j : I} (hj : j ∈ s) {c : ℂ} (hc : c ≠ 0) (hit : M j = c • P)
    (psum : (∑ i ∈ s,M i).PosSemidef) :
    powerAt psum 0 = P := by
  have top : SupportOf (M j) P := by
    refine ⟨?_,fix j hj,?_⟩
    · have he := (pos j hj).isHermitian.eq
      have right := congrArg Matrix.conjTranspose (fix j hj)
      rw [Matrix.conjTranspose_mul,he,hit,Matrix.smul_mul] at right
      have pp : P * Pᴴ = P := (smul_right_injective _ hc) right
      have star := congrArg Matrix.conjTranspose pp
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at star
      exact star.symm.trans pp
    · intro B eq
      rw [hit,Matrix.smul_mul] at eq
      exact (smul_eq_zero.mp eq).resolve_left hc
  exact ((sum_support_of_maximal s pos fix hj top).eq_powerAt psum).symm

end Holant.Pauli.UniformCenter
