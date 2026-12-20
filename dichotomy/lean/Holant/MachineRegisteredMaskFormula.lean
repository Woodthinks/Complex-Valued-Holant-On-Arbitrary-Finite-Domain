import Holant.MachineRegisteredMaskLetter

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix
open scoped Classical

theorem NamedAt.by_formula
    {A B C E₁ E₂ R X Y J K : Type} [Fintype A] [Fintype R] [Fintype X] [Fintype Y]
    [Field J] [Field K] {Q : Matrix X X K} {T : Matrix Y Y J}
    {searched : SlotLift Q A} {side : Bool} {idx : Y ≃ X} {φ : J →+* K} {S : SlotLift T R}
    {e₀ : A ≃ B} {g : B ≃ C} {u : A ≃ E₁} {v : A ≃ E₂}
    {h₁ : C = E₁} {h₃ : C = E₂} {h₄ : E₂ = R}
    (raw : NamedAt searched side (v.trans (Equiv.cast h₄)) idx φ S)
    (a : u = e₀.trans (g.trans (Equiv.cast h₁)))
    (b : v = e₀.trans (g.trans (Equiv.cast h₃)))
    (w : A ≃ R) (h₂ : E₁ = R) (read : w = u.trans (Equiv.cast h₂)) :
    NamedAt searched side w idx φ S := by
  exact NamedAt.change_composite raw read a b

end Holant.Oracle.Transfer.SlotLift
