import Holant.MachineRegisteredMaskEquations
import Holant.ResidueTerminalVisitBranchWord

/-! Read a shape letter at its fixed branch axis. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors.VisitBranch
open Matrix Oracle.Chart.JointFrame Oracle.Transfer
open scoped Classical

variable {D : Type} [Fintype D]
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (k : Axis (D := D) t)
  {X Y J K A : Type} [Fintype A] [Fintype X] [Fintype Y] [Field J] [Field K]
  {Q : Matrix X X K} {R : Matrix Y Y J} {searched : SlotLift Q A}
  {side : Bool} {letter : A ≃ ShapeLetter (slotShape (D := D) t k.1) k.2}
  {idx : Y ≃ X} {φ : J →+* K} {S : SlotLift R (ShapeLetter (slotShape (D := D) t k.1) k.2)}

/-- The shape's numbering is exactly the numbering of its slot in the branch. -/
theorem named_branch_letter (read : SlotLift.NamedAt searched side letter idx φ S) :
    SlotLift.NamedAt (C := Letter (D := D) t k) searched side letter idx φ S :=
  read

end Holant.Oracle.Modular.TerminalProjectors.VisitBranch
