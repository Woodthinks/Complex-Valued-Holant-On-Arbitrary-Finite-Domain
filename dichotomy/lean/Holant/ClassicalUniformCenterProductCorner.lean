import Holant.ClassicalUniformCenterProductIdentity

/-! The scalar center is the identity of its own supported block.
Its unit may be a proper ambient projection. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Conditional
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
  (Q : I → Op X) (unit : Op X)

theorem fuse_outer_unit_left (fixed : ∀ i,unit * Q i = Q i) :
    Link.fuse (Channel.outer unit ⊗ₖ (∑ i,Channel.outer (Q i))) =
      ∑ i,Channel.outer (Q i) := by
  have h := fuse_outer_products (fun _ : Unit => unit) Q
  simpa only [Fintype.sum_unique,fixed] using h

theorem fuse_outer_unit_right (fixed : ∀ i,Q i * unit = Q i) :
    Link.fuse ((∑ i,Channel.outer (Q i)) ⊗ₖ Channel.outer unit) =
      ∑ i,Channel.outer (Q i) := by
  have h := fuse_outer_products Q (fun _ : Unit => unit)
  simpa only [Fintype.sum_unique,fixed] using h

theorem productRange_corner_left (c : ℂ) (nonzero : c ≠ 0)
    (fixed : ∀ i,unit * Q i = Q i)
    (positive : (∑ i,Channel.outer (Q i)).PosSemidef)
    (idempotent : (∑ i,Channel.outer (Q i)) * (∑ i,Channel.outer (Q i)) =
      ∑ i,Channel.outer (Q i)) :
    productRange (c • Channel.outer unit) (∑ i,Channel.outer (Q i)) =
      ∑ i,Channel.outer (Q i) := by
  apply productRange_of_fuse_scalar _ _ _ positive idempotent nonzero
  rw [Matrix.smul_kronecker,Link.fuse_scaled,fuse_outer_unit_left Q unit fixed]

theorem productRange_corner_right (c : ℂ) (nonzero : c ≠ 0)
    (fixed : ∀ i,Q i * unit = Q i)
    (positive : (∑ i,Channel.outer (Q i)).PosSemidef)
    (idempotent : (∑ i,Channel.outer (Q i)) * (∑ i,Channel.outer (Q i)) =
      ∑ i,Channel.outer (Q i)) :
    productRange (∑ i,Channel.outer (Q i)) (c • Channel.outer unit) =
      ∑ i,Channel.outer (Q i) := by
  apply productRange_of_fuse_scalar _ _ _ positive idempotent nonzero
  rw [Matrix.kronecker_smul,Link.fuse_scaled,fuse_outer_unit_right Q unit fixed]

theorem productRange_corner_self (c : ℂ) (nonzero : c ≠ 0)
    (unitIdem : unit * unit = unit)
    (positive : (c • Channel.outer unit).PosSemidef)
    (idempotent : (c • Channel.outer unit) * (c • Channel.outer unit) = c • Channel.outer unit) :
    productRange (c • Channel.outer unit) (c • Channel.outer unit) = c • Channel.outer unit := by
  apply productRange_of_fuse_scalar _ _ _ positive idempotent nonzero
  rw [Matrix.smul_kronecker,Matrix.kronecker_smul,Link.fuse_scaled,Link.fuse_scaled,
    Link.fuse_product,unitIdem,smul_smul]

end Holant.Pauli.History
