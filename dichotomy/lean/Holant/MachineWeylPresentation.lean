import Holant.MachineWeylLine
import Holant.MachineWeylPlanes

/-!
# Physical Pauli lines after a change of basis

The dual representative is the entrywise complex conjugate before
the basis change. Arbitrary invertible changes preserve the line
presentation, with the inverse transpose on the dual copy.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Projective
open Matrix Channel Oracle.Chart
variable {X G : Type} [Fintype X] [DecidableEq X]
  [Fintype G] [AddCommGroup G] (T : Projective X G)

def dualLine (i : G) := (T.U i)ᴴᵀ

theorem line_pair (i : G) :
    Oracle.Chart.Weyl.Pair (T.lineProjector i) (T.U i) (T.dualLine i)
      (Fintype.card X : ℂ)⁻¹ := by
  constructor
  · rw [dualLine,← Matrix.transpose_mul,T.unit,Matrix.transpose_one]
  · rfl

theorem moved_pair (i : G) {U V : Op X} (uv : U * V = 1) (vu : V * U = 1) :
    Oracle.Chart.Weyl.Pair
      (Stack.action U V * T.lineProjector i * Stack.action V U)
      (U * T.U i * V) (Vᵀ * T.dualLine i * Uᵀ) (Fintype.card X : ℂ)⁻¹ :=
  (T.line_pair i).gauge uv vu

end Holant.Pauli.Projective
