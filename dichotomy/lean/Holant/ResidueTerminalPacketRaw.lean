import Holant.ClassicalTerminalLineMarginal
import Holant.ResidueTerminalSourceSlot

/-! The normalized physical packet projector can be written with the
rational spectator inverse, without adjoining a square root. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel
open scoped Classical

variable {X A B I : Type} [Fintype X] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype I] [AddCommGroup I]
  (U : Matrix X (A × B) ℂ) (T : Projective A I)

omit [Fintype X] in
/-- Both the matrix and its raw adjoint can subsequently be reduced in
one common place; the denominator is the spectator cardinality. -/
theorem packetLine_raw (i : I) :
    packetLine U T i = raw U * T.lineProjector i *
      ((Fintype.card B : ℂ)⁻¹ • (raw U)ᴴ) := by
  have unitB : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have square : factor B * factor B = (Fintype.card B : ℂ)⁻¹ := by
    apply mul_right_cancel₀ unitB
    rw [unit,inv_mul_cancel₀ unitB]
  rw [packetLine,expand,lift,Matrix.conjTranspose_smul,real,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,square]

end Holant.Pauli.Slot.Hilbert
