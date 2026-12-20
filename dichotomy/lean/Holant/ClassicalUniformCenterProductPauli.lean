import Holant.ClassicalUniformCenterProductCut
import Holant.ClassicalUniformCenterPauli

/-! The complete Pauli center is unchanged by the product-span
operation used to combine prefix centers. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel History
open scoped Classical Kronecker

variable {X G : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype G] [AddCommGroup G] (T : Projective X G)

theorem productRange_pauli : productRange (pauliSpan T) (pauliSpan T) = pauliSpan T := by
  classical
  apply productRange_same_of_fuse _ (pauliSpan_positive T) (pauliSpan_idempotent T)
  have sectors : Conditional.Sectors T.lineProjector :=
    ⟨T.line_resolution.adj,T.line_resolution.idem,T.line_resolution.orth,T.line_resolution.nz⟩
  simpa [pauliSpan] using fuse_same_sectors T.lineProjector sectors

end Holant.Pauli.UniformCenter
