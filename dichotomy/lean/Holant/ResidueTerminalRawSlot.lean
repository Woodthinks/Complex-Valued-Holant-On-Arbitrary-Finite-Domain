import Holant.ResidueTerminalPacketJointSlot
import Holant.ClassicalRouteRawPointSlot

/-! The unnormalized physical slot lift is precisely the rational
slot embedding in the same sector frame. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Oracle.Chart.JointFrame Oracle.Chart.Weyl Channel.Filtration.ReplayOp
open scoped Classical

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)] [∀ i,Nonempty (A i)]

omit [Fintype D] [DecidableEq D] in
/-- This identity keeps the slot letter coordinates, not only the
associated projector. -/
theorem raw_chart_slotEmbedding (U : Matrix D (Word A) ℂ) (i : I) :
    raw (Slot.chart U i) = stack U Uᴴ * slotEmbedding (A := A) i := by
  exact raw_chart_joint U i

end Holant.Pauli.Slot.Hilbert
