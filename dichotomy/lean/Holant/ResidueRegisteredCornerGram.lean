import Holant.ResidueRegisteredCenterRegular
import Holant.ClassicalUniformCenterOuter

/-! Explicit fusion coefficients for both states of every physical
packet corner, including proper blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel Conditional History Descent Channel.Filtration.ReplayOp Oracle.Chart.Transfer
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X I K : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Nonempty I]
  [Field K] (Q : I → Op X) (sectors : Sectors Q) (traceOne : ∀ i,Matrix.trace (Q i) = 1)

def cornerWeight : ℂ := (Fintype.card I : ℂ)⁻¹

def cornerFusionScale (a b : Bool) : ℂ :=
  if a && b then 1 else cornerWeight (I := I)

include sectors traceOne in
omit [DecidableEq X] [Nonempty I] in
theorem cornerState_positive (a : Bool) :
    (cornerState Q (cornerWeight (I := I)) a).PosSemidef := by
  cases a
  · exact Conditional.Sectors.scalarCorner_positive (Q := Q)
  · exact sectors.outer_span_positive traceOne

include sectors traceOne in
omit [DecidableEq X] in
theorem cornerState_idempotent (a : Bool) :
    cornerState Q (cornerWeight (I := I)) a * cornerState Q (cornerWeight (I := I)) a =
      cornerState Q (cornerWeight (I := I)) a := by
  cases a
  · exact sectors.scalarCorner_idempotent traceOne
  · exact sectors.outer_span_idempotent traceOne

include sectors in
omit [DecidableEq I] [Nonempty I] in
theorem fuse_cornerState (a b : Bool) :
    Link.fuse (cornerState Q (cornerWeight (I := I)) a ⊗ₖ
      cornerState Q (cornerWeight (I := I)) b) =
      cornerFusionScale (I := I) a b • cornerState Q (cornerWeight (I := I)) (a || b) := by
  cases a <;> cases b
  · simp only [cornerState,cornerFusionScale,Bool.false_and,Bool.false_or,Bool.false_eq_true,ite_false]
    rw [Matrix.smul_kronecker,Matrix.kronecker_smul,Link.fuse_scaled,Link.fuse_scaled,
      Link.fuse_product,sectors.sum_idem,smul_smul]
  · simp only [cornerState,cornerFusionScale,Bool.false_and,Bool.false_or,Bool.false_eq_true,ite_false,ite_true]
    rw [Matrix.smul_kronecker,Link.fuse_scaled,
      fuse_outer_unit_left Q (∑ i,Q i) sectors.sum_fix]
  · simp only [cornerState,cornerFusionScale,Bool.true_and,Bool.true_or,Bool.false_eq_true,ite_false,ite_true]
    rw [Matrix.kronecker_smul,Link.fuse_scaled,
      fuse_outer_unit_right Q (∑ i,Q i) sectors.fix_sum]
  · simp only [cornerState,cornerFusionScale,Bool.true_and,Bool.true_or,ite_true,one_smul]
    exact fuse_same_sectors Q sectors

include sectors traceOne in
theorem cornerFusion_gram (a b : Bool) :
    Link.fuse (cornerState Q (cornerWeight (I := I)) a ⊗ₖ
        cornerState Q (cornerWeight (I := I)) b) *
      (Link.fuse (cornerState Q (cornerWeight (I := I)) a ⊗ₖ
        cornerState Q (cornerWeight (I := I)) b))ᴴ =
      (cornerFusionScale (I := I) a b * star (cornerFusionScale (I := I) a b)) •
        cornerState Q (cornerWeight (I := I)) (a || b) := by
  rw [fuse_cornerState Q sectors a b,Matrix.conjTranspose_smul,
    (cornerState_positive Q sectors traceOne (a || b)).isHermitian.eq,
    Matrix.smul_mul,Matrix.mul_smul,cornerState_idempotent Q sectors traceOne,smul_smul]

omit [DecidableEq I] in
theorem cornerFusion_scale_scalar (v : Place K) {p : ℕ} [CharP K p]
    (small : Fintype.card I < p) (a b : Bool) :
    let t : K := if a && b then 1 else (Fintype.card I : K)⁻¹
    Scalar v (cornerFusionScale (I := I) a b * star (cornerFusionScale (I := I) a b)) (t ^ 2) ∧
      t ^ 2 ≠ 0 := by
  have positive : 0 < Fintype.card I := Fintype.card_pos
  have nonzero : (Fintype.card I : K) ≠ 0 := by
    intro zero
    exact small.not_ge (Nat.le_of_dvd positive ((CharP.cast_eq_zero_iff K p _).mp zero))
  cases a <;> cases b
  all_goals simp only [cornerFusionScale,cornerWeight,Bool.false_and,Bool.true_and,
    Bool.false_eq_true,ite_false,ite_true,star_one,one_mul,one_pow]
  all_goals first
    | exact ⟨by simpa using Scalar.nat v 1,one_ne_zero⟩
    | have h := ((Scalar.nat v (Fintype.card I)).inv nonzero).pow 2
      refine ⟨?_,pow_ne_zero 2 (inv_ne_zero nonzero)⟩
      simpa [pow_two] using h

end Holant.Pauli.UniformCenter
