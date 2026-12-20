import Holant.MachineRouteFlattenGauge
import Holant.MachineRouteIdentityGauge
import Holant.MachineRouteToralDensity

/-! The actual dual-density non-bond certificate survives arbitrary
independent invertible slot gauges over the common residue field. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli.Change Oracle.Transfer
open scoped Classical Kronecker

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  (i j : I) (different : i ≠ j) (align : D i ≃ D j)
  (U V : ∀ t,Matrix (D t) (D t) K)

omit [Fintype I] [DecidableEq I] [∀ (i : I), Nonempty (D i)] in
theorem pairGauge_inverse (h : ∀ t,U t * V t = 1) :
    pairGauge i j align U * pairGauge i j align V = 1 := by
  have first : pairGauge i j align U = U i ⊗ₖ (U j).submatrix align align := by
    ext a b
    rfl
  have second : pairGauge i j align V = V i ⊗ₖ (V j).submatrix align align := by
    ext a b
    rfl
  rw [first,second,← Matrix.mul_kronecker_mul,h i,
    Matrix.submatrix_mul_equiv,h j,Matrix.submatrix_one_equiv,Matrix.one_kronecker_one]

omit [∀ (i : I), Nonempty (D i)] in
theorem restGauge_inverse (h : ∀ t,V t * U t = 1) :
    restGauge i j U * restGauge i j V = 1 := by
  rw [restGauge,restGauge,← Matrix.transpose_mul,kron_mul]
  simp only [h,kron_one,Matrix.transpose_one]

theorem flattenPair_scaled_kron (c : K) (f : Config D → K) :
    Matrix.of (flattenPair i j different (f := fun _ : Unit => c • (kron U *ᵥ f)) align ()) =
      (c • pairGauge i j align U) *
        Matrix.of (flattenPair i j different (f := fun _ : Unit => f) align ()) * restGauge i j U := by
  have eq : Matrix.of (flattenPair i j different (f := fun _ : Unit => c • (kron U *ᵥ f)) align ()) =
      c • Matrix.of (flattenPair i j different (f := fun _ : Unit => kron U *ᵥ f) align ()) := by
    ext a z
    rfl
  rw [eq,flattenPair_kron,Matrix.smul_mul,Matrix.smul_mul]

theorem nonbond_gauge_not_oneLine (c scalar : K) (hc : c ≠ 0) (hs : scalar ≠ 0)
    (uv : ∀ t,U t * V t = 1) (vu : ∀ t,V t * U t = 1)
    (f g : Config D → K)
    (density : Matrix.of (flattenPair i j different (f := fun _ : Unit => f) align ()) *
      flattenPairDual i j different align g = scalar •
        (1 : Matrix (D i × D i) (D i × D i) K))
    (dimension : 1 < Fintype.card (D i)) :
    ¬OneLine (Matrix.of (flattenPair i j different
      (f := fun _ : Unit => c • (kron U *ᵥ f)) align ())) := by
  rw [flattenPair_scaled_kron]
  apply identity_density_gauge_not_oneLine
    (c • pairGauge i j align U) (c⁻¹ • pairGauge i j align V)
    (restGauge i j U) (restGauge i j V) scalar hs
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hc,one_smul,
      pairGauge_inverse i j align U V uv]
  · rw [restGauge_inverse i j U V vu]
    have dec : (inferInstance : DecidableEq (PairRest (D := D) i j)) =
        (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
    exact congrArg (fun d : DecidableEq (PairRest (D := D) i j) => (@Matrix.one _ K d _ _).one) dec
  · exact density
  · exact dimension

end Holant.Oracle.Chart.Weyl
