import Holant.ClassicalUniformCenterProductCut
import Holant.ClassicalUniformCenterPauli

/-! The scalar identity center is neutral for the product of center
subspaces, up to an irrelevant nonzero normalization. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel UniformCenter
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]

theorem fuse_outer_one_left (A : I → Op X) :
    Link.fuse (Channel.outer (1 : Op X) ⊗ₖ (∑ i,Channel.outer (A i))) =
      ∑ i,Channel.outer (A i) := by
  have h := fuse_outer_products (fun _ : Unit => (1 : Op X)) A
  simpa only [Fintype.sum_unique,Matrix.one_mul] using h

theorem fuse_outer_one_right (A : I → Op X) :
    Link.fuse ((∑ i,Channel.outer (A i)) ⊗ₖ Channel.outer (1 : Op X)) =
      ∑ i,Channel.outer (A i) := by
  have h := fuse_outer_products A (fun _ : Unit => (1 : Op X))
  simpa only [Fintype.sum_unique,Matrix.mul_one] using h

theorem fuse_outer_one_self :
    Link.fuse (Channel.outer (1 : Op X) ⊗ₖ Channel.outer (1 : Op X)) =
      Channel.outer (1 : Op X) := by
  rw [Link.fuse_product,Matrix.one_mul]

theorem fuse_scaled_one_left (c : ℂ) (A : I → Op X) :
    Link.fuse ((c • Channel.outer (1 : Op X)) ⊗ₖ (∑ i,Channel.outer (A i))) =
      c • ∑ i,Channel.outer (A i) := by
  rw [Matrix.smul_kronecker,Link.fuse_scaled,fuse_outer_one_left]

theorem fuse_scaled_one_right (c : ℂ) (A : I → Op X) :
    Link.fuse ((∑ i,Channel.outer (A i)) ⊗ₖ (c • Channel.outer (1 : Op X))) =
      c • ∑ i,Channel.outer (A i) := by
  rw [Matrix.kronecker_smul,Link.fuse_scaled,fuse_outer_one_right]

theorem productRange_of_fuse_scalar (A B P : Op (X × X))
    (positive : P.PosSemidef) (idempotent : P * P = P)
    {c : ℂ} (nonzero : c ≠ 0) (fused : Link.fuse (A ⊗ₖ B) = c • P) :
    productRange A B = P := by
  have gram : Link.fuse (A ⊗ₖ B) * (Link.fuse (A ⊗ₖ B))ᴴ = (c * star c) • P := by
    rw [fused,Matrix.conjTranspose_smul,positive.isHermitian.eq,Matrix.smul_mul,
      Matrix.mul_smul,idempotent,smul_smul]
  have scaledPositive : ((c * star c) • P).PosSemidef := gram ▸ Matrix.posSemidef_self_mul_conjTranspose _
  have same : powerAt (Matrix.posSemidef_self_mul_conjTranspose (Link.fuse (A ⊗ₖ B))) 0 =
      powerAt scaledPositive 0 := History.power_eq _ _ gram 0
  have support : SupportOf P P := ⟨positive.isHermitian.eq,idempotent,fun _ zero => zero⟩
  unfold productRange
  rw [same,Pauli.powerAt_zero_smul positive (mul_ne_zero nonzero (star_ne_zero.mpr nonzero))
    scaledPositive,← support.eq_powerAt positive]

theorem productRange_identity_self (c : ℂ) (nonzero : c ≠ 0)
    (positive : (c • Channel.outer (1 : Op X)).PosSemidef)
    (idempotent : (c • Channel.outer (1 : Op X)) * (c • Channel.outer (1 : Op X)) =
      c • Channel.outer (1 : Op X)) :
    productRange (c • Channel.outer (1 : Op X)) (c • Channel.outer (1 : Op X)) =
      c • Channel.outer (1 : Op X) := by
  apply productRange_of_fuse_scalar _ _ _ positive idempotent nonzero
  rw [Matrix.smul_kronecker,Matrix.kronecker_smul,Link.fuse_scaled,Link.fuse_scaled,
    fuse_outer_one_self,smul_smul]

theorem productRange_scalar_one_left (c : ℂ) (nonzero : c ≠ 0) (A : I → Op X)
    (positive : (∑ i,Channel.outer (A i)).PosSemidef)
    (idempotent : (∑ i,Channel.outer (A i)) * (∑ i,Channel.outer (A i)) =
      ∑ i,Channel.outer (A i)) :
    productRange (c • Channel.outer (1 : Op X)) (∑ i,Channel.outer (A i)) =
      ∑ i,Channel.outer (A i) := by
  let P := ∑ i,Channel.outer (A i)
  have fused : Link.fuse ((c • Channel.outer (1 : Op X)) ⊗ₖ P) = c • P :=
    fuse_scaled_one_left c A
  have gram : Link.fuse ((c • Channel.outer (1 : Op X)) ⊗ₖ P) *
      (Link.fuse ((c • Channel.outer (1 : Op X)) ⊗ₖ P))ᴴ = (c * star c) • P := by
    rw [fused,Matrix.conjTranspose_smul,positive.isHermitian.eq,Matrix.smul_mul,
      Matrix.mul_smul,idempotent,smul_smul]
  have scaledPositive : ((c * star c) • P).PosSemidef := gram ▸ Matrix.posSemidef_self_mul_conjTranspose _
  have same : powerAt (Matrix.posSemidef_self_mul_conjTranspose
      (Link.fuse ((c • Channel.outer (1 : Op X)) ⊗ₖ P))) 0 = powerAt scaledPositive 0 :=
    History.power_eq _ _ gram 0
  have support : SupportOf P P := ⟨positive.isHermitian.eq,idempotent,fun _ zero => zero⟩
  unfold productRange
  rw [same,Pauli.powerAt_zero_smul positive (mul_ne_zero nonzero (star_ne_zero.mpr nonzero))
    scaledPositive,← support.eq_powerAt positive]

theorem productRange_scalar_one_right (c : ℂ) (nonzero : c ≠ 0) (A : I → Op X)
    (positive : (∑ i,Channel.outer (A i)).PosSemidef)
    (idempotent : (∑ i,Channel.outer (A i)) * (∑ i,Channel.outer (A i)) =
      ∑ i,Channel.outer (A i)) :
    productRange (∑ i,Channel.outer (A i)) (c • Channel.outer (1 : Op X)) =
      ∑ i,Channel.outer (A i) := by
  let P := ∑ i,Channel.outer (A i)
  have fused : Link.fuse (P ⊗ₖ (c • Channel.outer (1 : Op X))) = c • P :=
    fuse_scaled_one_right c A
  have gram : Link.fuse (P ⊗ₖ (c • Channel.outer (1 : Op X))) *
      (Link.fuse (P ⊗ₖ (c • Channel.outer (1 : Op X))))ᴴ = (c * star c) • P := by
    rw [fused,Matrix.conjTranspose_smul,positive.isHermitian.eq,Matrix.smul_mul,
      Matrix.mul_smul,idempotent,smul_smul]
  have scaledPositive : ((c * star c) • P).PosSemidef := gram ▸ Matrix.posSemidef_self_mul_conjTranspose _
  have same : powerAt (Matrix.posSemidef_self_mul_conjTranspose
      (Link.fuse (P ⊗ₖ (c • Channel.outer (1 : Op X))))) 0 = powerAt scaledPositive 0 :=
    History.power_eq _ _ gram 0
  have support : SupportOf P P := ⟨positive.isHermitian.eq,idempotent,fun _ zero => zero⟩
  unfold productRange
  rw [same,Pauli.powerAt_zero_smul positive (mul_ne_zero nonzero (star_ne_zero.mpr nonzero))
    scaledPositive,← support.eq_powerAt positive]

end Holant.Pauli.History
