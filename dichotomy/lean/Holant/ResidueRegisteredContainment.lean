import Holant.ClassicalUniformCenterOuter
import Holant.ClassicalUniformCenterPacketCorner

/-! The packet center contains the scalar center even when its
multiplicity space has dimension greater than one. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Conditional.Sectors
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X I : Type} [Fintype X] [Fintype I]
  {Q : I → Op X} (sectors : Sectors Q) (traceOne : ∀ i,Matrix.trace (Q i) = 1)

include sectors traceOne in
theorem span_scalar :
    (∑ i,Channel.outer (Q i)) * Channel.outer (∑ i,Q i) = Channel.outer (∑ i,Q i) := by
  rw [Matrix.sum_mul]
  have eq (i : I) : Channel.outer (Q i) * Channel.outer (∑ j,Q j) =
      Matrix.vecMulVec (pack (Q i)) (star (pack (∑ j,Q j))) := by
    rw [Channel.outer,Channel.outer,Matrix.vecMulVec_mul_vecMulVec,
      Channel.pack_trace,sectors.adj,sectors.fix_sum,traceOne]
    simp
  simp only [eq]
  ext a b
  simp [Matrix.sum_apply,Matrix.vecMulVec_apply,Channel.outer,Channel.pack,Finset.sum_mul]

end Holant.Pauli.Conditional.Sectors

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Conditional
open scoped Classical MatrixOrder ComplexOrder

variable {X A B G : Type} [Fintype X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype G] [AddCommGroup G] (U : Matrix X (A × B) ℂ) (T : Projective A G)

theorem packet_absorbs_scalar (iso : Uᴴ * U = 1) (c : ℂ) :
    (∑ i,Channel.outer (packetLine U T i)) * (c • Channel.outer (space U)) =
      c • Channel.outer (space U) := by
  rw [Matrix.mul_smul]
  have h := (packetLine_sectors U T iso).span_scalar (packetLine_trace U T iso)
  rw [packetLine_total] at h
  rw [h]

end Holant.Pauli.Slot.Hilbert
