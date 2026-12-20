import Holant.MachineRegisteredMaskNumbering

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

variable {D A C X Y J K : Type} [Fintype D] [DecidableEq D]
  [Fintype A] [DecidableEq A] [Fintype C] [Fintype X] [Fintype Y]
  [Field J] [Field K] {P Q : Matrix X X K} {R : Matrix Y Y J}




omit [DecidableEq D] in
theorem NamedAt.change {searched : SlotLift Q D} {side : Bool}
    {letter : D ≃ C} {idx : Y ≃ X} {φ : J →+* K} {S : SlotLift R C}
    (read : NamedAt searched side letter idx φ S)
    {f : D ≃ C} (same : f = letter) :
    NamedAt searched side f idx φ S := by
  subst f
  exact read

end Holant.Oracle.Transfer.SlotLift
