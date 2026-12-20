import Holant.ClassicalUniformPrefixLineEmbedding
import Holant.ClassicalUniformCenterScalarCopy
import Holant.ClassicalUniformCenterGuardedRPR
import Holant.ClassicalUniformCenterScalarFold
import Holant.ClassicalUniformCenterScalar

/-! The scalar KMS input on a proper slot is guarded in the same
physical coordinates as the complete packet. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel UniformCenter
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  (U : Matrix X (A × B) ℂ)

omit [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem space_ambient_pair_left (isometry : Uᴴ * U = 1) :
    paired (U * Uᴴ) (U * Uᴴ) * space U = space U := by
  rw [space,← Matrix.mul_assoc,local_support isometry]

omit [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem space_ambient_pair_right (isometry : Uᴴ * U = 1) :
    space U * paired (U * Uᴴ) (U * Uᴴ) = space U := by
  have h := congrArg Matrix.conjTranspose (space_ambient_pair_left U isometry)
  simpa only [Matrix.conjTranspose_mul,paired_star,
    Matrix.conjTranspose_conjTranspose,(space_positive U).isHermitian.eq] using h

def scalarInputWeight : ℂ :=
  (Fintype.card (A × B) : ℂ)⁻¹ * star ((Fintype.card (A × B) : ℂ)⁻¹)

omit [DecidableEq A] [DecidableEq B] in
theorem scalarInputWeight_ne : scalarInputWeight (A := A) (B := B) ≠ 0 := by
  have n : (Fintype.card (A × B) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact mul_ne_zero (inv_ne_zero n) (star_ne_zero.mpr (inv_ne_zero n))

theorem guarded_scalar_input_rearrange (isometry : Uᴴ * U = 1) :
    guardedRearrange (space U) (outer (identityLine U)) =
      scalarInputWeight (A := A) (B := B) • outer (space U) := by
  rw [guardedRearrange,identityLine,identity_line_outer U isometry,outer_smul,rearrange_smul,
    Matrix.mul_smul,Matrix.smul_mul,← lineWeave_outer_outer,
    guarded_weave_outer_of (space U) (outer (U * Uᴴ)) (space_positive U).isHermitian.eq,
    network_outer,space_ambient_pair_right U isometry,projection isometry]
  rfl

theorem scalar_input_rearrange (isometry : Uᴴ * U = 1) :
    rearrange (outer (identityLine U)) =
      scalarInputWeight (A := A) (B := B) • outer (paired (U * Uᴴ) (U * Uᴴ)) := by
  rw [identityLine,identity_line_outer U isometry,outer_smul,rearrange_smul,rearrange_outer_outer]
  rfl

omit [DecidableEq X] [Nonempty A] in
theorem guarded_ambient_pair_outer (isometry : Uᴴ * U = 1) :
    paired (space U) (space U) * outer (paired (U * Uᴴ) (U * Uᴴ)) *
      paired (space U) (space U) = outer (space U) := by
  rw [← rearrange_outer_outer,← lineWeave_outer_outer,
    guarded_weave_outer_of (space U) (outer (U * Uᴴ)) (space_positive U).isHermitian.eq,
    network_outer,space_ambient_pair_right U isometry,projection isometry]

theorem scalar_input_oneSided_range (isometry : Uᴴ * U = 1) :
    powerAt (oneSidedGuardGram_positive (space U) (outer (identityLine U))) 0 =
      Route.line (pack (space U)) := by
  let E : Op X := U * Uᴴ
  let T := paired E E
  let α := scalarInputWeight (A := A) (B := B)
  let n : ℂ := (Fintype.card (A × B) : ℂ) ^ 2
  have eHerm : Eᴴ = E := by simp [E,Matrix.conjTranspose_mul]
  have eIdem : E * E = E := by
    change (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,isometry,Matrix.one_mul]
  have tHerm : Tᴴ = T := by simp [T,paired_star,eHerm]
  have tIdem : T * T = T := by unfold T; rw [paired_mul,eIdem]
  have tTrace : trace T = n := by
    unfold T n
    rw [paired,Matrix.trace_kronecker,Matrix.trace_transpose,eHerm,
      show trace E = (Fintype.card (A × B) : ℂ) by
        simp [E,Matrix.trace_mul_comm,isometry],pow_two]
  have square : outer T * (outer T)ᴴ = n • outer T := by
    rw [show (outer T)ᴴ = outer T from (Matrix.posSemidef_vecMulVec_self_star _).isHermitian.eq,
      Channel.outer,Matrix.vecMulVec_mul_vecMulVec,pack_trace,tHerm,tIdem,tTrace,Matrix.vecMulVec_smul]
  have coef : α * star α * n ≠ 0 :=
    mul_ne_zero (mul_ne_zero scalarInputWeight_ne (star_ne_zero.mpr scalarInputWeight_ne))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
  have gram : oneSidedGuardGram (space U) (outer (identityLine U)) =
      (α * star α * n) • outer (space U) := by
    have base : rangeGram (outer (identityLine U)) = (α * star α * n) • outer T := by
      rw [rangeGram,scalar_input_rearrange U isometry]
      change (α • outer T) * (α • outer T)ᴴ = _
      rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,square,smul_smul,smul_smul]
    rw [oneSidedGuardGram,base,paired_star,(space_positive U).isHermitian.eq,
      Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg ((α * star α * n) • ·) (guarded_ambient_pair_outer U isometry)
  have scaled : ((α * star α * n) • outer (space U)).PosSemidef := by
    rw [← gram]
    exact oneSidedGuardGram_positive _ _
  unfold Route.line
  exact (History.power_eq _ _ gram 0).trans
    (Pauli.powerAt_zero_smul (Matrix.posSemidef_vecMulVec_self_star _) coef scaled)

theorem space_identityLine (isometry : Uᴴ * U = 1) :
    space U * identityLine U = identityLine U := by
  have fixed : space U *ᵥ pack (U * Uᴴ) = pack (U * Uᴴ) := by
    simpa only [Slot.action_one] using space_action_fixed U isometry (1 : Op A)
  rw [identityLine,identity_line_outer U isometry,Channel.outer,Matrix.mul_smul,
    Matrix.mul_vecMulVec,fixed]

theorem scalar_input_range (isometry : Uᴴ * U = 1) :
    guardedRangeSupport (space U) (outer (identityLine U)) = Route.line (pack (space U)) := by
  let α := scalarInputWeight (A := A) (B := B)
  let n : ℂ := Fintype.card (A × A)
  have nonzero : α * star α * n ≠ 0 :=
    mul_ne_zero (mul_ne_zero scalarInputWeight_ne (star_ne_zero.mpr scalarInputWeight_ne))
      (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have square : outer (space U) * outer (space U) = n • outer (space U) := by
    rw [Channel.outer,Matrix.vecMulVec_mul_vecMulVec,pack_trace,
      (space_positive U).isHermitian.eq,projection isometry,space_trace U isometry,Matrix.vecMulVec_smul]
  have gram : guardedRangeGram (space U) (outer (identityLine U)) =
      (α * star α * n) • outer (space U) := by
    rw [guardedRangeGram,guarded_scalar_input_rearrange U isometry,
      Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
      show (outer (space U))ᴴ = outer (space U) from
        (Matrix.posSemidef_vecMulVec_self_star _).isHermitian.eq,
      square,smul_smul,smul_smul]
  have scaled : ((α * star α * n) • outer (space U)).PosSemidef := by
    rw [← gram]
    exact guardedRangeGram_positive _ _
  unfold guardedRangeSupport Route.line
  exact (History.power_eq _ _ gram 0).trans
    (Pauli.powerAt_zero_smul (Matrix.posSemidef_vecMulVec_self_star _) nonzero scaled)

theorem scalar_input_guard_supports_agree (isometry : Uᴴ * U = 1) :
    powerAt (oneSidedGuardGram_positive (space U) (outer (identityLine U))) 0 =
      guardedRangeSupport (space U) (outer (identityLine U)) := by
  rw [scalar_input_oneSided_range U isometry,scalar_input_range U isometry]

private theorem line_overlap {Z : Type} [Fintype Z] [DecidableEq Z] (v u : Z → ℂ)
    (overlap : star v ⬝ᵥ u ≠ 0) :
    Route.line (Route.line v *ᵥ u) = Route.line v := by
  have left : star v ᵥ* Route.line v = star v := by
    simpa only [Matrix.star_mulVec,(Route.line_pos v).isHermitian.eq] using
      congrArg star (Route.line_fixes v)
  have live : Route.line v *ᵥ u ≠ 0 := by
    intro zero
    exact overlap (calc
      star v ⬝ᵥ u = (star v ᵥ* Route.line v) ⬝ᵥ u := by rw [left]
      _ = star v ⬝ᵥ (Route.line v *ᵥ u) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = 0 := by rw [zero,dotProduct_zero])
  obtain ⟨a,eq⟩ := (Route.line_image v (Route.line v *ᵥ u)).mp ⟨u,rfl⟩
  rw [eq] at live ⊢
  exact Route.line_smul v (fun h => live (by rw [h,zero_smul]))

/-- The range line has nonzero overlap with the identity line. -/
theorem guarded_scalar_input_center (isometry : Uᴴ * U = 1) :
    guardedCenter (space U) (outer (identityLine U)) (Matrix.posSemidef_vecMulVec_self_star _) =
      scalarSlotCenter U := by
  have overlap : star (pack (space U)) ⬝ᵥ pack (identityLine U) ≠ 0 := by
    rw [pack_trace,(space_positive U).isHermitian.eq,space_identityLine U isometry,
      identityLine_trace U isometry]
    exact one_ne_zero
  let R := Route.line (pack (space U))
  let w := R *ᵥ pack (identityLine U)
  have gram : guardedCenterGram (space U) (outer (identityLine U)) =
      Matrix.vecMulVec w (star w) := by
    rw [guardedCenterGram,scalar_input_range U isometry,(Route.line_pos _).isHermitian.eq,
      Channel.outer,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
    unfold w R
    rw [Matrix.star_mulVec,(Route.line_pos _).isHermitian.eq]
  have reg : guardedCenter (space U) (outer (identityLine U))
      (Matrix.posSemidef_vecMulVec_self_star _) = Route.line w :=
    History.power_eq _ _ gram 0
  exact reg.trans ((line_overlap _ _ overlap).trans
    (Route.line_of_scaled_projection (pack (space U)) (scalarSlotCenter_positive U)
      (scalarSlotCenter_idempotent U isometry)
      (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')) rfl))

end Holant.Pauli.Slot.Hilbert
