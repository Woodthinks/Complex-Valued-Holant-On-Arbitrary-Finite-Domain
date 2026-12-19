import Holant.MachinePureProjective
import Holant.MachineEigenlines

/-!
# An eigenline on the residual ket, including its arbitrary scale

Trace one determines a dual to the unnormalized ket. The translated
row test on the group of product representatives implies that every
nonzero expectation has squared modulus one. Orthogonal projection
then shows that the operator fixes the ket line with that eigenvalue.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Projective
open Matrix Channel Quadratic ClassicalSum

open scoped ComplexOrder
variable {X G : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype G] [AddCommGroup G]

omit [Nonempty X] in
theorem equality {v : X → ℂ} {U : Op X} {c : ℂ}
    (norm : (c • star v) ⬝ᵥ v = 1) (unit : Uᴴ * U = 1)
    (mass : Complex.normSq ((c • star v) ⬝ᵥ (U *ᵥ v)) = 1) :
    U *ᵥ v = ((c • star v) ⬝ᵥ (U *ᵥ v)) • v := by
  let z := (c • star v) ⬝ᵥ (U *ᵥ v)
  let w := U *ᵥ v
  have zz : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj,show Complex.normSq z = 1 from mass,Complex.ofReal_one]
  have ww : star w ⬝ᵥ w = star v ⬝ᵥ v := by
    rw [show w = U *ᵥ v from rfl,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec,unit,Matrix.one_mulVec]
  have vw : star v ⬝ᵥ w = z * (star v ⬝ᵥ v) := by
    rw [smul_dotProduct,smul_eq_mul] at norm
    change _ = ((c • star v) ⬝ᵥ w) * _
    rw [smul_dotProduct,smul_eq_mul,mul_right_comm,norm,one_mul]
  have wv : star w ⬝ᵥ v = star z * (star v ⬝ᵥ v) := by
    rw [star_dotProduct,vw,star_mul,← star_dotProduct v v,mul_comm]
  change w = z • v
  apply sub_eq_zero.mp
  apply dotProduct_star_self_eq_zero.mp
  rw [star_sub,star_smul,sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,vw,sub_self,mul_zero,
    sub_zero,ww,wv,← mul_assoc,zz,one_mul,sub_self]

omit [Nonempty X] [DecidableEq X] in
theorem trace_weight (c : ℂ) (v : X → ℂ) (U : Op X) :
    trace ((c • vecMulVec v (star v)) * U) = (c • star v) ⬝ᵥ (U *ᵥ v) := by
  rw [Matrix.smul_mul,Matrix.trace_smul,Matrix.vecMulVec_mul,Matrix.trace_vecMulVec,
    smul_dotProduct,dotProduct_comm,← Matrix.dotProduct_mulVec]

variable (T : Projective X G) {v : X → ℂ} {c : ℂ}

theorem follow (norm : (c • star v) ⬝ᵥ v = 1)
    (h : T.DensityTest (c • vecMulVec v (star v))) (g : G) :
    Follows v (c • star v) (T.U g) := by
  intro nz
  have t : trace (c • vecMulVec v (star v)) = 1 := by
    rw [Matrix.trace_smul,Matrix.trace_vecMulVec,dotProduct_comm]
    rwa [smul_dotProduct] at norm
  have hz : T.weight (c • vecMulVec v (star v)) g ≠ 0 := by
    rw [weight,trace_weight]
    exact Complex.normSq_eq_zero.not.mpr nz
  have e := positive_is_one (z := T.weight _) (fun _ => Complex.normSq_nonneg _)
    (T.origin t) (Tested.translated h) hz
  rw [weight,trace_weight] at e
  exact equality norm (T.unit g) e

end Holant.Pauli.Projective
