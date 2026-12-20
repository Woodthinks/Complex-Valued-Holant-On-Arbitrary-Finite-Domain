import Holant.ClassicalTerminalIdentitySlot
import Holant.ClassicalUniformCenterPauli
import Holant.ClassicalFlat

/-! The zero label of any projective packet is the identity line of
its physical block, including a nontrivial slot and spectator. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel
open scoped Classical ComplexOrder

variable {X A B G : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype G] [AddCommGroup G]
  (U : Matrix X (A × B) ℂ) (T : Projective A G)

theorem packetLine_zero_identity (isometry : Uᴴ * U = 1) :
    packetLine U T 0 = Route.line (pack (U * Uᴴ)) := by
  obtain ⟨c,eq⟩ := T.zero_line
  have live : c ≠ 0 := by
    intro zero
    apply T.nz 0
    rw [eq,zero,zero_smul]
  have action : Slot.action U (T.U 0) = c • (U * Uᴴ) := by
    rw [eq,Slot.action_apply,Matrix.smul_kronecker,Channel.expand_scalar,
      Matrix.one_kronecker_one,Channel.expand,Matrix.mul_one]
  have formula : packetLine U T 0 =
      (History.normalizer A B * (c * star c)) •
        Matrix.vecMulVec (pack (U * Uᴴ)) (star (pack (U * Uᴴ))) := by
    rw [packetLine_formula,action,UniformCenter.outer_smul,smul_smul]
    rfl
  have sectors := packetLine_sectors U T isometry
  have scale : History.normalizer A B * (c * star c) ≠ 0 :=
    mul_ne_zero (packet_normalizer_positive (A := A) (B := B)).ne'
      (mul_ne_zero live (star_ne_zero.mpr live))
  exact (Route.line_of_scaled_projection _ (sectors.positive 0) (sectors.idem 0) scale formula).symm

end Holant.Pauli.Slot.Hilbert
