import Holant.ResidueIntrinsicCoefficients
import Holant.ClassicalKron

/-! A nonvanishing integral array in a product of unitary frames gives
the two coefficient identities at once. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section

namespace Holant.Pauli.Change.Coefficients
open Matrix Channel Oracle.Chart Descent
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {ν : Place K} {f : Config D → ℂ} {C : ∀ i,Op (D i)}

def ofRotation (u v : Config D → ν.A) (mass : ν.reduce (v ⬝ᵥ u) ≠ 0)
    (rotation : ∀ i,(C i)ᴴ * C i = 1)
    (conj : ν.A.subtype ∘ v = star (ν.A.subtype ∘ u))
    (c : ℂ) (nz : c ≠ 0) (eq : Weyl.kron C *ᵥ f = c • (ν.A.subtype ∘ u)) :
    Coefficients ν f C where
  primal := u
  dual := v
  mass := mass
  source := ⟨c⁻¹,by rw [eq,inv_smul_smul₀ nz]⟩
  pair := by
    have iso : (Weyl.kron C)ᴴ * Weyl.kron C = 1 := Change.kron_iso C rotation
    have unscale : ν.A.subtype ∘ u = c⁻¹ • (Weyl.kron C *ᵥ f) := by
      rw [eq,inv_smul_smul₀ nz]
    refine ⟨star (c⁻¹),fun w => ?_⟩
    rw [conj,unscale,star_smul,smul_dotProduct,smul_eq_mul,
      Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,iso,Matrix.one_mulVec]

end Holant.Pauli.Change.Coefficients
