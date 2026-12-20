import Holant.MachineRegisteredMaskRenaming
import Holant.MachineFibreGaugeEnd
import Holant.MachineFibreGaugePort
import Holant.ResidueTerminalVisitAxisLetter

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section


namespace Holant.Oracle.Transfer.SlotLift
open Matrix
open scoped Classical

theorem NamedAt.change_composite
    {A B C E₁ E₂ R X Y J K : Type} [Fintype A] [Fintype R] [Fintype X] [Fintype Y]
    [Field J] [Field K] {Q : Matrix X X K} {T : Matrix Y Y J}
    {searched : SlotLift Q A} {side : Bool} {idx : Y ≃ X} {φ : J →+* K} {S : SlotLift T R}
    {e₀ : A ≃ B} {g : B ≃ C} {u : A ≃ E₁} {v : A ≃ E₂} {w : A ≃ R}
    {h₁ : C = E₁} {h₂ : E₁ = R} {h₃ : C = E₂} {h₄ : E₂ = R}
    (raw : NamedAt searched side (v.trans (Equiv.cast h₄)) idx φ S)
    (read : w = u.trans (Equiv.cast h₂))
    (a : u = e₀.trans (g.trans (Equiv.cast h₁)))
    (b : v = e₀.trans (g.trans (Equiv.cast h₃))) :
    NamedAt searched side w idx φ S := by
  apply raw.change
  rw [read,a,b]
  exact Holant.Oracle.Modular.TerminalProjectors.gaugePortLetter_trans e₀ g

end Holant.Oracle.Transfer.SlotLift
