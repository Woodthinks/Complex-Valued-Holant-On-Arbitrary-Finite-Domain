import Holant.ClassicalLiftSimple
import Holant.ClassicalRestriction

/-! Independent unitary changes and nonzero scalar rescaling preserve
the flat one-slot marginals used by the local bond test. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli.Change.FlatSlots
open Matrix Channel Bundle
open scoped Classical ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {f : Config D → ℂ} (flat : FlatSlots f)

include flat in
theorem unitary (U : ∀ i,Matrix (D i) (D i) ℂ)
    (left : ∀ i,(U i)ᴴ * U i = 1) (right : ∀ i,U i * (U i)ᴴ = 1) :
    FlatSlots (kron U *ᵥ f) := by
  intro i
  obtain ⟨a,positive,eq⟩ := flat i
  refine ⟨a,positive,?_⟩
  rw [reduced_expand U left f i,eq,Channel.expand,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,right i]

include flat in
theorem of_unitary_coefficients (U : ∀ i,Matrix (D i) (D i) ℂ)
    (left : ∀ i,(U i)ᴴ * U i = 1) (right : ∀ i,U i * (U i)ᴴ = 1)
    {g : Config D → ℂ} {c : ℂ} (nonzero : c ≠ 0)
    (form : ∀ x,(kron U *ᵥ f) x = c * g x) : FlatSlots g := by
  have eq : c • g = kron U *ᵥ f := by
    funext x
    exact (form x).symm
  have inverse : g = c⁻¹ • (kron U *ᵥ f) := by
    rw [← eq,smul_smul,inv_mul_cancel₀ nonzero,one_smul]
  rw [inverse]
  exact (flat.unitary U left right).scaled (inv_ne_zero nonzero)

end Holant.Pauli.Change.FlatSlots
