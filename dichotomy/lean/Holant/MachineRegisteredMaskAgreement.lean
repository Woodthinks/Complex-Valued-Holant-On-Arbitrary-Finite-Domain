import Holant.MachineRegisteredMaskFormula

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift

/-- A letter cut out by the cell and the numbered padding, independent
of the final shape cast. -/
def LetterThrough {A B C E : Type} (p : A ≃ B) (g : B ≃ C) (u : A ≃ E) : Prop :=
  ∃ h : C = E,u = p.trans (g.trans (Equiv.cast h))

theorem letter_through {A B C E : Type} {p : A ≃ B} {g : B ≃ C} {u : A ≃ E}
    {h : C = E} (eq : u = p.trans (g.trans (Equiv.cast h))) :
    LetterThrough p g u := ⟨h,eq⟩

theorem LetterThrough.name
    {A B C E₁ E₂ R X Y J K : Type} [Fintype A] [Fintype R] [Fintype X] [Fintype Y]
    [Field J] [Field K] {Q : Matrix X X K} {T : Matrix Y Y J}
    {searched : SlotLift Q A} {side : Bool} {idx : Y ≃ X} {φ : J →+* K} {S : SlotLift T R}
    {p : A ≃ B} {g : B ≃ C} {u : A ≃ E₁} {v : A ≃ E₂}
    {h₄ : E₂ = R}
    (a : LetterThrough p g u) (b : LetterThrough p g v)
    (raw : NamedAt searched side (v.trans (Equiv.cast h₄)) idx φ S)
    (w : A ≃ R) (h₂ : E₁ = R) (read : w = u.trans (Equiv.cast h₂)) :
    NamedAt searched side w idx φ S :=
  a.elim fun _ left => b.elim fun _ right =>
    NamedAt.by_formula raw left right w h₂ read

end Holant.Oracle.Transfer.SlotLift
