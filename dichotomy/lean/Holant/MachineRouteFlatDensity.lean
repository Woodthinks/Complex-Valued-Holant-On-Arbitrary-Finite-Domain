import Holant.MachineRouteToralDensity
import Holant.ClassicalLiftSimple

/-! Flattening the two chosen physical slots uses exactly the pair
bundle in the flat-slot structural theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli.Change Pauli.Change.Bundle
open scoped Classical Kronecker ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  (i j : I) (different : i ≠ j) (align : D i ≃ D j)

omit [(i : I) → DecidableEq (D i)] in
/-- The head order is the same order used by `FlatSlots.product`; the
second head is only renamed by `align`. -/
theorem flattenPair_density (f : Config D → ℂ) :
    let M := Matrix.of (flattenPair i j different (f := fun _ : Unit => f) align ())
    M * Mᴴ = (reduced f ((one D j).add i (by simpa using different))).submatrix
      (fun q => (q.1,align q.2)) (fun q => (q.1,align q.2)) := by
  ext q r
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,
    Matrix.of_apply,flattenPair,reduced,unfoldAt,pairWord]
  rfl

theorem flattenPair_flat_product (f : Config D → ℂ) (flat : FlatSlots f)
    (ready : Ready f) (notBond : ¬ready.Bond i j) :
    ∃ c : ℂ,0 < c ∧
      let M := Matrix.of (flattenPair i j different (f := fun _ : Unit => f) align ())
      M * Mᴴ = c • (1 : Matrix (D i × D i) (D i × D i) ℂ) := by
  obtain ⟨c,hc,eq⟩ := flat.product ready (show i ∉ ({j} : Finset I) by simpa using different) notBond
  refine ⟨c,hc,?_⟩
  dsimp only
  rw [flattenPair_density i j different align f,eq]
  ext q r
  simp only [Matrix.submatrix_apply,Matrix.smul_apply,Matrix.one_apply]
  have injective : Function.Injective (fun q : D i × D i => (q.1,align q.2)) := by
    intro a b eq
    exact Prod.ext (congrArg (fun t : D i × D j => t.1) eq) (align.injective (congrArg (fun t : D i × D j => t.2) eq))
  simp [injective.eq_iff]

end Holant.Oracle.Chart.Weyl
