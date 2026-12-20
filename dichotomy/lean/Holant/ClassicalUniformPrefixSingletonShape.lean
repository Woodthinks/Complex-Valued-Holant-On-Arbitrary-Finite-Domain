import Holant.ClassicalControlledBlockSpan
import Holant.ClassicalUniformCenterScalarFold
import Holant.ClassicalUniformCenterScalarCopy

/-! Exact RPR inputs for the two single-block KMS cases on a physical
slot: the identity line and the complete slot. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel UniformCenter History
open scoped Classical MatrixOrder ComplexOrder

variable {X A B Y : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y]
  (U : Matrix X (A × B) ℂ)

theorem line_identityLine_outer (isometry : Uᴴ * U = 1) :
    Route.line (pack (identityLine U)) = outer (identityLine U) := by
  let Q := identityLine U
  have positive : (outer Q).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have idem : outer Q * outer Q = outer Q := by
    rw [Channel.outer,Matrix.vecMulVec_mul_vecMulVec,pack_trace,
      (show Qᴴ = Q from (Route.line_pos _).isHermitian.eq),
      (show Q * Q = Q from Route.line_idem _),
      (show trace Q = 1 from identityLine_trace U isometry),one_smul]
  exact Route.line_of_scaled_projection (pack Q) positive idem one_ne_zero (by simp [Channel.outer,Q])

theorem line_space_scalar (isometry : Uᴴ * U = 1) :
    Route.line (pack (space U)) = scalarSlotCenter U := by
  exact Route.line_of_scaled_projection (pack (space U)) (scalarSlotCenter_positive U)
    (scalarSlotCenter_idempotent U isometry)
    (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')) rfl

omit [DecidableEq Y] in
theorem branch_scalar_input (model : Option (Blocks (X × X) Y)) (isometry : Uᴴ * U = 1)
    (inhabited : Nonempty (Fin (branchCount model)))
    (only : ∀ i,branchLine model i = identityLine U) :
    branchBlockSpan model = outer (identityLine U) := by
  rw [branchBlockSpan_single model (identityLine U) inhabited only,line_identityLine_outer U isometry]

omit [DecidableEq Y] in
theorem branch_full_input (model : Option (Blocks (X × X) Y)) (isometry : Uᴴ * U = 1)
    (inhabited : Nonempty (Fin (branchCount model)))
    (only : ∀ i,branchLine model i = space U) :
    branchBlockSpan model = scalarSlotCenter U := by
  rw [branchBlockSpan_single model (space U) inhabited only,line_space_scalar U isometry]

omit [DecidableEq Y] in
theorem branch_packet_input {I : Type} [Fintype I] [AddCommGroup I] [DecidableEq I]
    (model : Option (Blocks (X × X) Y)) (T : Projective A I) (isometry : Uᴴ * U = 1)
    (e : Fin (branchCount model) ≃ I)
    (lines : ∀ i,branchLine model i = packetLine U T (e i)) :
    branchBlockSpan model = ∑ i,outer (packetLine U T i) := by
  let Q := packetLine U T
  have sectors := packetLine_sectors U T isometry
  have traceOne := packetLine_trace U T isometry
  have ranges : Set.range (fun i => pack (branchLine model i)) = Set.range (fun i => pack (Q i)) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e i,congrArg pack (lines i).symm⟩
    · rintro ⟨i,rfl⟩
      refine ⟨e.symm i,?_⟩
      exact congrArg pack ((lines _).trans (congrArg (packetLine U T) (e.apply_symm_apply i)))
  apply branchBlockSpan_eq_of_range model (∑ i,outer (Q i))
    (sectors.outer_span_positive traceOne).isHermitian.eq (sectors.outer_span_idempotent traceOne)
  rw [outer_span_range Q sectors traceOne,ranges]

end Holant.Pauli.Slot.Hilbert
