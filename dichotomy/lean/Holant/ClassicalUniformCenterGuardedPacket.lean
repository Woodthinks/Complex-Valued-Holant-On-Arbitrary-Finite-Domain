import Holant.ClassicalUniformCenterSlotScalar
import Holant.ClassicalUniformCenterGuardedShape
import Holant.ClassicalUniformCenterOuter

/-! On an actual complete packet, guarded rearrangement is a positive
scalar multiple of the packet center. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel UniformCenter
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X A B I : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype I] [AddCommGroup I] (U : Matrix X (A × B) ℂ) (T : Projective A I)

omit [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem packet_rearrange_eq_weave :
    rearrange (∑ i,Channel.outer (packetLine U T i)) =
      lineWeave (∑ i,Channel.outer (packetLine U T i)) := by
  rw [rearrange_sum,lineWeave_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [packetLine_formula,outer_smul,rearrange_smul,lineWeave_smul,
    lineWeave_outer_outer]

omit [DecidableEq X] in
theorem guarded_packet_rearrange (isometry : Uᴴ * U = 1) :
    Channel.paired (space U) (space U) *
        rearrange (∑ i,Channel.outer (packetLine U T i)) *
        Channel.paired (space U) (space U) =
      completeWeaveWeight (A := A) (B := B) (I := I) •
        ∑ i,Channel.outer (packetLine U T i) := by
  rw [packet_rearrange_eq_weave U T]
  exact guarded_complete_packet U T isometry

omit [DecidableEq X] in
theorem packet_rearrange_hermitian (isometry : Uᴴ * U = 1) :
    (rearrange (∑ i,Channel.outer (packetLine U T i)))ᴴ =
      rearrange (∑ i,Channel.outer (packetLine U T i)) := by
  have positive := (packetLine_sectors U T isometry).outer_span_positive
    (packetLine_trace U T isometry)
  rw [packet_rearrange_eq_weave U T]
  unfold lineWeave
  rw [Matrix.conjTranspose_submatrix,positive.isHermitian.eq]

omit [DecidableEq X] in
theorem packet_rearrange_idempotent (isometry : Uᴴ * U = 1) :
    rearrange (∑ i,Channel.outer (packetLine U T i)) *
        rearrange (∑ i,Channel.outer (packetLine U T i)) =
      rearrange (∑ i,Channel.outer (packetLine U T i)) := by
  have idem := (packetLine_sectors U T isometry).outer_span_idempotent
    (packetLine_trace U T isometry)
  rw [packet_rearrange_eq_weave U T]
  unfold lineWeave
  rw [Matrix.submatrix_mul_equiv,idem]

omit [DecidableEq X] in
theorem packet_oneSided_gram (isometry : Uᴴ * U = 1) :
    oneSidedGuardGram (space U) (∑ i,Channel.outer (packetLine U T i)) =
      completeWeaveWeight (A := A) (B := B) (I := I) •
        ∑ i,Channel.outer (packetLine U T i) := by
  have guardStar : (paired (space U) (space U))ᴴ = paired (space U) (space U) := by
    rw [paired_star,(space_positive U).isHermitian.eq]
  rw [oneSidedGuardGram,rangeGram,guardStar,packet_rearrange_hermitian U T isometry,
    packet_rearrange_idempotent U T isometry,guarded_packet_rearrange U T isometry]

theorem packet_guard_supports_agree (isometry : Uᴴ * U = 1) :
    powerAt (oneSidedGuardGram_positive (space U) (∑ i,Channel.outer (packetLine U T i))) 0 =
      guardedRangeSupport (space U) (∑ i,Channel.outer (packetLine U T i)) := by
  let P := ∑ i,Channel.outer (packetLine U T i)
  let w := completeWeaveWeight (A := A) (B := B) (I := I)
  have positive : P.PosSemidef :=
    (packetLine_sectors U T isometry).outer_span_positive (packetLine_trace U T isometry)
  have idem : P * P = P :=
    (packetLine_sectors U T isometry).outer_span_idempotent (packetLine_trace U T isometry)
  have live : w ≠ 0 := completeWeaveWeight_ne (A := A) (B := B) (I := I)
  have starLive : star w ≠ 0 := star_ne_zero.mpr live
  have first : oneSidedGuardGram (space U) P = w • P := packet_oneSided_gram U T isometry
  have second : guardedRangeGram (space U) P = (w * star w) • P := by
    change guardedRearrange (space U) P * (guardedRearrange (space U) P)ᴴ = _
    rw [guardedRearrange,guarded_packet_rearrange U T isometry,
      Matrix.conjTranspose_smul,positive.isHermitian.eq,Matrix.smul_mul,Matrix.mul_smul,
      idem,smul_smul]
  apply guardSupports_eq_of_scalar _ _ (inv_ne_zero starLive)
  rw [first,second,smul_smul]
  congr 1
  field_simp [live,starLive]

theorem guarded_packet_center (isometry : Uᴴ * U = 1) :
    let P := ∑ i,Channel.outer (packetLine U T i)
    let positive : P.PosSemidef :=
      (packetLine_sectors U T isometry).outer_span_positive (packetLine_trace U T isometry)
    guardedCenter (space U) P positive = P := by
  let P := ∑ i,Channel.outer (packetLine U T i)
  let w := completeWeaveWeight (A := A) (B := B) (I := I)
  have positive : P.PosSemidef :=
    (packetLine_sectors U T isometry).outer_span_positive (packetLine_trace U T isometry)
  have idem : P * P = P :=
    (packetLine_sectors U T isometry).outer_span_idempotent (packetLine_trace U T isometry)
  have live : w * star w ≠ 0 :=
    mul_ne_zero (completeWeaveWeight_ne (A := A) (B := B) (I := I))
      (star_ne_zero.mpr (completeWeaveWeight_ne (A := A) (B := B) (I := I)))
  have gram : guardedRangeGram (space U) P = (w * star w) • P := by
    change guardedRearrange (space U) P * (guardedRearrange (space U) P)ᴴ = _
    rw [guardedRearrange,guarded_packet_rearrange U T isometry,
      Matrix.conjTranspose_smul,positive.isHermitian.eq,Matrix.smul_mul,Matrix.mul_smul,
      idem,smul_smul]
  have scaledPositive : ((w * star w) • P).PosSemidef := by
    rw [← gram]
    exact guardedRangeGram_positive _ _
  have support : SupportOf P P := ⟨positive.isHermitian.eq,idem,fun _ zero => zero⟩
  have range : guardedRangeSupport (space U) P = P := by
    unfold guardedRangeSupport
    rw [History.power_eq _ scaledPositive gram 0,Pauli.powerAt_zero_smul positive live scaledPositive,
      ← support.eq_powerAt positive]
  have second : guardedCenterGram (space U) P = P := by
    rw [guardedCenterGram,range,positive.isHermitian.eq,idem,idem]
  change guardedCenter (space U) P positive = P
  unfold guardedCenter
  rw [History.power_eq _ positive second 0,← support.eq_powerAt positive]

end Holant.Pauli.Slot.Hilbert
