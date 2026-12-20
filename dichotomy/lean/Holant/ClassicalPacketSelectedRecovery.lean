import Holant.ClassicalPacketRecovery

/-! The selected matched branch recovers the exact original packet copy,
independently of its chosen matched-block presentation. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Conditional Channel.Filtration.ReplayOp
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [Nonempty I]
  {E : I → Op X} (sectors : Sectors E) (traceOne : ∀ i,trace (E i) = 1)
  (model : Option (Channel.Blocks X X))

include sectors traceOne in
theorem branchLine_selected_copy
    (rho : branchRho model = (trace (copyTable (E := E)))⁻¹ • copyTable (E := E)) :
    Register.control (branchLine model) (branchLine model) = copyTable (E := E) := by
  have normalized : branchNormalized model = copyTable (E := E) := by
    have actual := branchNormalized_left model
    have expected := copyTable_left_normalize sectors traceOne
    let W := (trace (copyTable (E := E)))⁻¹ • copyTable (E := E)
    have hp : W.PosSemidef := by
      unfold W
      rw [← rho]
      exact branchRho_positive model
    have inv := power_eq (Channel.left_pos (branchRho_positive model))
      (Channel.left_pos hp) (congrArg Channel.left rho) (-1)
    rw [← actual, inv, rho]
    exact expected
  obtain ⟨positive,recovery⟩ := branchLine_recovery model
  have fixed : powerAt positive 0 = copyTable (E := E) := by
    have clasp_eq : clasp (branchNormalized model) (branchNormalized model) =
        copyTable (E := E) := by
      rw [normalized]
      exact sectors.clasp_copy traceOne
    rw [power_eq positive (copyTable_positive sectors)
      ((congrArg₂ (· * ·) clasp_eq clasp_eq).trans (copyTable_idem sectors)) 0]
    exact copyTable_fixed sectors
  exact recovery.symm.trans fixed

end Holant.Pauli.History
