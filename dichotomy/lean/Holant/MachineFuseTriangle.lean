import Holant.MachineFuseTest

/-!
# Comparing independent matrix-line bases

A mixed tensor of three lines measures the squared trace of a
translated overlap. The middle wire is the transposed projection.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Triangle
open Matrix Channel
open scoped Kronecker
variable {X I J : Type} [Fintype X] [DecidableEq X]

def jointLine (A B C : Op X) : Slots X → ℂ :=
  fun r => (pack A r.1.1 * star (pack B r.1.2)) * pack C r.2

omit [Fintype X] [DecidableEq X] in
theorem mixed_outer (A B C : Op X) :
    (outer A ⊗ₖ (outer B)ᵀ) ⊗ₖ outer C =
      vecMulVec (jointLine A B C) (star (jointLine A B C)) := by
  ext
  simp only [outer,Matrix.kroneckerMap_apply,Matrix.transpose_apply,Matrix.vecMulVec_apply,
    Pi.star_apply,jointLine,star_mul',star_star]
  ring

theorem joint_trace (A B C : Op X) :
    star (ket X) ⬝ᵥ jointLine A B C = trace (C * (Bᴴ * A)) := by
  have hs : star (ket X) = ket X := by
    ext
    simp [ket,Pi.single_apply]
  rw [hs,ket,sum_dotProduct]
  simp only [single_dotProduct,one_mul,Fintype.sum_prod_type,legs,jointLine,
    Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  change (A k i * star (B k j)) * C i j = _
  ac_rfl

theorem mixed_trace (A B C : Op X) :
    trace (((outer A ⊗ₖ (outer B)ᵀ) ⊗ₖ outer C) * state X) =
      (Complex.normSq (trace (C * (Bᴴ * A))) : ℂ) := by
  rw [mixed_outer,state,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_smul,
    dotProduct_comm (jointLine A B C),joint_trace,smul_eq_mul,← Complex.mul_conj,mul_comm]
  apply congrArg (trace (C * (Bᴴ * A)) * ·)
  rw [← joint_trace]
  simp only [dotProduct,Complex.star_def,map_sum,map_mul,Complex.conj_conj,Pi.star_apply,mul_comm]

variable [Fintype I] [AddCommGroup I] [Fintype J] [AddCommGroup J]
  (T : Projective X I) (V : Projective X J)

theorem mixed_value (i a : I) (j : J) :
    trace (((V.lineProjector j ⊗ₖ (T.lineProjector i)ᵀ) ⊗ₖ T.lineProjector a) * state X) =
      (Fintype.card X : ℂ)⁻¹ ^ 3 * T.comparison V (i,j) a := by
  simp only [Projective.lineProjector,Matrix.transpose_smul,Matrix.smul_kronecker,
    Matrix.kronecker_smul,smul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
    mixed_trace,Projective.comparison,pow_succ,pow_zero,one_mul,mul_assoc]

end Holant.Pauli.Triangle
