import Holant.ScalarCoverProbeIntegral
import Holant.ScalarCoverVertexSlice

/-! The integral tensor of the wire representatives and its two
specializations in the complex and residue charts. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Descent Channel
open scoped Classical

variable {K I : Type} [Field K] {ν : Place K} [Fintype I] {D : I → Type}
  (U : ∀ i,Matrix (D i) (D i) ν.A)

def liftedTensor {R : Type} [CommRing R] {I : Type} [Fintype I] {D : I → Type}
    (U : ∀ i,Matrix (D i) (D i) R) : Matrix (∀ i,D i) (∀ i,D i) R :=
  Matrix.of fun x y => ∏ i,U i (x i) (y i)

theorem liftedTensor_reduce :
    (liftedTensor U).map ν.reduce = kron (fun i => (U i).map ν.reduce) := by
  ext x y
  exact map_prod ν.reduce _ _

theorem liftedTensor_conjugate [DecidableEq I] [∀ i,Fintype (D i)]
    (R M : ∀ i,Channel.Op (D i)) (t : I → ℂˣ)
    (up : ∀ i,(U i).map ν.A.subtype = (t i).val • (R i * M i * (R i)ᴴ)) :
    (liftedTensor U).map ν.A.subtype =
      (∏ i,(t i).val) • (kron R * kron M * (kron R)ᴴ) := by
  have star : (kron R)ᴴ = kron (fun i => (R i)ᴴ) := by
    ext i j
    simp only [kron,Matrix.conjTranspose_apply,Matrix.of_apply,star_prod]
  rw [star,kron_mul,kron_mul]
  ext x y
  change ν.A.subtype (∏ i,U i (x i) (y i)) = (∏ i,(t i).val) *
    ∏ i,(R i * M i * (R i)ᴴ) (x i) (y i)
  rw [map_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun P : Channel.Op (D i) => P (x i) (y i)) (up i)

end Holant.Oracle.Chart.Weyl
