import Holant.ClassicalTerminalIdentityLines
import Holant.ClassicalTerminalLineMarginal
import Holant.ClassicalTensor

/-! The unregistered one-dimensional slot uses the identity line of
its current physical block. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Route
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

theorem line_of_scaled_projection (v : X → ℂ) {P : Op X} {c : ℂ}
    (positive : P.PosSemidef) (idem : P * P = P) (nonzero : c ≠ 0)
    (eq : P = c • vecMulVec v (star v)) : line v = P := by
  let R := vecMulVec v (star v)
  have inverse : R = c⁻¹ • P := by rw [eq,smul_smul,inv_mul_cancel₀ nonzero,one_smul]
  have support : SupportOf R P := {
    hermitian := positive.isHermitian.eq
    fixed := by rw [inverse,Matrix.mul_smul,idem]
    kernel B zero := by
      rw [inverse,Matrix.smul_mul] at zero
      exact (smul_eq_zero.mp zero).resolve_left (inv_ne_zero nonzero) }
  exact (support.eq_powerAt (Matrix.posSemidef_vecMulVec_self_star v)).symm

end Holant.Pauli.Route

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Nonempty A] [Subsingleton A] [Fintype B] [DecidableEq B] [Nonempty B]
  (U : Matrix X (A × B) ℂ)

theorem trivial_packet_is_block_identity (isometry : Uᴴ * U = 1) (i : Fin 1) :
    packetLine U (Projective.trivial A) i = Route.line (pack (U * Uᴴ)) := by
  have sec := packetLine_sectors U (Projective.trivial A) isometry
  have scale : 0 < History.normalizer A B := packet_normalizer_positive (A := A) (B := B)
  have eq : packetLine U (Projective.trivial A) i =
      History.normalizer A B • vecMulVec (pack (U * Uᴴ)) (star (pack (U * Uᴴ))) := by
    simpa [Projective.trivial,Slot.action_one,Channel.outer] using packetLine_formula U (Projective.trivial A) i
  exact (Route.line_of_scaled_projection _ (sec.positive i) (sec.idem i) scale.ne' eq).symm

end Holant.Pauli.Slot.Hilbert
