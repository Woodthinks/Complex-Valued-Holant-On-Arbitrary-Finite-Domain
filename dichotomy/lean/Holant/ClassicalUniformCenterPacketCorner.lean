import Holant.ClassicalUniformCenterOuter
import Holant.ClassicalTerminalLineMarginal

/-! The actual packet of a physical block supplies the two-state
center product law, including its spectator factor. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Conditional UniformCenter History
open scoped Classical

variable {X A B G : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype G] [AddCommGroup G] (U : Matrix X (A × B) ℂ) (T : Projective A G)

theorem packet_center_product (isometry : Uᴴ * U = 1) (a b : Bool) :
    productRange (cornerState (packetLine U T) (Fintype.card G : ℂ)⁻¹ a)
      (cornerState (packetLine U T) (Fintype.card G : ℂ)⁻¹ b) =
      cornerState (packetLine U T) (Fintype.card G : ℂ)⁻¹ (a || b) := by
  let _ : Nonempty G := ⟨0⟩
  exact productRange_corner_state_normalized (packetLine_sectors U T isometry)
    (packetLine_trace U T isometry) a b

omit [DecidableEq X] [Nonempty B] in
theorem packet_center_scalar (_isometry : Uᴴ * U = 1) :
    cornerState (packetLine U T) (Fintype.card G : ℂ)⁻¹ false =
      (Fintype.card A ^ 2 : ℂ)⁻¹ • Channel.outer (space U) := by
  rw [cornerState,packetLine_total,T.cardinality]
  simp

end Holant.Pauli.Slot.Hilbert
