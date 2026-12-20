import Holant.MachineRegisteredMaskRenaming

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift

/-- Naming through equal physical and coded coordinate maps is unaffected
by the proof identifying the range of the named slot. -/
theorem NamedAt.aligned
    {A E R X Y J K : Type} [Fintype A] [Fintype R] [Fintype X] [Fintype Y]
    [Field J] [Field K] {Q : Matrix X X K} {T : Matrix Y Y J}
    {searched : SlotLift Q A} {side : Bool} {idx : Y ≃ X} {φ : J →+* K} {S : SlotLift T R}
    {u v : A ≃ E} {h : E = R}
    (same : u = v)
    (raw : NamedAt searched side (v.trans (Equiv.cast h)) idx φ S)
    (w : A ≃ R) (h' : E = R) (read : w = u.trans (Equiv.cast h')) :
    NamedAt searched side w idx φ S :=
  raw.change (read.trans (congrArg (fun e => Equiv.trans e (Equiv.cast h')) same))

end Holant.Oracle.Transfer.SlotLift
