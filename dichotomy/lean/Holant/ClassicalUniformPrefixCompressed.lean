import Holant.ClassicalUniformPrefixSupport
import Holant.ClassicalUniformPrefixMarginal

/-! Intrinsic coordinates for an arbitrary prefix retain the entire
joint state with the next position, including dependent prefixes. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.PrefixSupport

open Matrix Channel
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  [∀ i,DecidableEq (D i)]
  {f : Config D → ℂ} {ready : Ready f} {s : Finset I}
  (K : Change.PrefixSupport ready s) {j : I} (outside : j ∉ s)

/-- The unnormalized compressed joint matrix in the physical support
coordinates of the prefix. -/
def compressedJoint : Op (D j × Fin K.dim) :=
  expand (K.jointInclusion (j := j))ᴴ
    (reduced f ((Bundle.view D s).add j outside))

theorem compressedJoint_positive : (K.compressedJoint outside).PosSemidef :=
  expand_pos _ (reduced_psd f ((Bundle.view D s).add j outside))

theorem compressedJoint_expand :
    expand (K.jointInclusion (j := j)) (K.compressedJoint outside) =
      reduced f ((Bundle.view D s).add j outside) := by
  unfold compressedJoint jointInclusion
  apply right_support_compress K.inclusion
    (reduced_psd f ((Bundle.view D s).add j outside))
  rw [rest (Bundle.view D s) outside]
  exact K.support_fixes_marginal

end Holant.Pauli.Change.PrefixSupport
