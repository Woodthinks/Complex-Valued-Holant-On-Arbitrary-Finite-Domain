import Holant.ResidueTerminalPacketJointSlot
import Holant.MachineScanPlace

/-! The actual physical packet line is obtained by composing its
same-place slot frame, slot projector and readback. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Channel.Filtration.ReplayOp Oracle.Chart.JointFrame Oracle.Chart.Weyl
  Oracle.Chart.Transfer Descent
open scoped Classical

variable {I D G K : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype G] [AddCommGroup G] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)] [∀ i,Nonempty (A i)]
  (ν : Place K) (U : Matrix D (Word A) ℂ) (i : I) (T : Projective (A i) G)
  (left : Matrix (D × D) (A i × A i) K)
  (right : Matrix (A i × A i) (D × D) K)
  (line : G → Matrix (A i × A i) (A i × A i) K)
  (alongLeft : Along ν (stack U Uᴴ * slotEmbedding i) left)
  (alongRight : Along ν (slotReadback i * stack Uᴴ U) right)
  (alongLine : ∀ j,Along ν (T.lineProjector j) (line j))

include alongLeft alongRight alongLine in
omit [Fintype D] [DecidableEq D] in
theorem packetLine_along_joint_slot (j : G) :
    Along ν (packetLine (Slot.chart U i) T j) (left * line j * right) := by
  rw [packetLine_joint_slot U i T j]
  exact (alongLeft.mul (alongLine j)).mul alongRight

end Holant.Pauli.Slot.Hilbert
