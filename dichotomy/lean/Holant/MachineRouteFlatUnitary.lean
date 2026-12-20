import Holant.MachineRouteFlatDensity
import Holant.ClassicalAlong

/-! The two-slot scalar density from the physical flatness theorem is
unchanged by independent unitary row-coordinate changes. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli Pauli.Change Pauli.Change.Bundle Channel
open scoped Classical Kronecker ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  (i j : I) (different : i ≠ j) (align : D i ≃ D j)

omit [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] in
theorem flattenPair_smul (c : ℂ) (f : Config D → ℂ) :
    Matrix.of (flattenPair i j different (f := fun _ : Unit => c • f) align ()) =
      c • Matrix.of (flattenPair i j different (f := fun _ : Unit => f) align ()) := by
  ext a b
  rfl

omit [(i : I) → DecidableEq (D i)] in
theorem flattenPair_density_smul (c : ℂ) (f : Config D → ℂ) :
    let M := Matrix.of (flattenPair i j different (f := fun _ : Unit => f) align ())
    let N := Matrix.of (flattenPair i j different (f := fun _ : Unit => c • f) align ())
    N * Nᴴ = (c * star c) • (M * Mᴴ) := by
  dsimp only
  rw [flattenPair_smul i j different align c f,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem flattenPair_flat_product_unitary (f : Config D → ℂ) (flat : FlatSlots f)
    (ready : Ready f) (notBond : ¬ready.Bond i j)
    (U : ∀ i,Matrix (D i) (D i) ℂ)
    (left : ∀ i,(U i)ᴴ * U i = 1) (right : ∀ i,U i * (U i)ᴴ = 1) :
    ∃ c : ℂ,0 < c ∧
      let M := Matrix.of (flattenPair i j different (f := fun _ : Unit => (Change.kron U *ᵥ f)) align ())
      M * Mᴴ = c • (1 : Matrix (D i × D i) (D i × D i) ℂ) := by
  have outside : i ∉ ({j} : Finset I) := by simpa using different
  obtain ⟨c,positive,product⟩ := flat.product ready outside notBond
  let q := (one D j).add i outside
  have along : Change.Along U q q (U i ⊗ₖ U j) :=
    (Change.Along.single U left i).pair (Change.Along.single U left j) (by simpa using outside) (by simp)
  have inverse : (U i ⊗ₖ U j) * (U i ⊗ₖ U j)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,right i,right j,
      Matrix.one_kronecker_one]
  have density : reduced (Change.kron U *ᵥ f) q = c • 1 := by
    rw [along.reduce left f,product,Channel.expand,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,inverse]
  refine ⟨c,positive,?_⟩
  dsimp only
  rw [flattenPair_density i j different align (Change.kron U *ᵥ f),density]
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.smul_apply,Matrix.one_apply]
  have injective : Function.Injective (fun q : D i × D i => (q.1,align q.2)) := by
    intro a b eq
    exact Prod.ext (congrArg (fun v : D i × D j => v.1) eq) (align.injective (congrArg (fun v : D i × D j => v.2) eq))
  simp [injective.eq_iff]

end Holant.Oracle.Chart.Weyl
