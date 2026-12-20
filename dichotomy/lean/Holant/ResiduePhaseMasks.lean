import Holant.ResiduePhaseSlotTurn

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Chart.Transfer Pauli.Route
open scoped Classical

variable {X A B Y Z K : Type} [Fintype X] [DecidableEq X] [Fintype A] [Fintype B]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [Field K] {P Q : Matrix X X K}
  (s : SlotLift P A) (t : SlotLift Q B) (e : Y ≃ X) (a : Z ≃ A) (b : Z ≃ B)
  (g h : Coordinates X K)


variable {Pc : Matrix X X ℂ} {c : SlotLift Pc A} {u : Coordinates X ℂ} {ν : Descent.Place K}
  {s g} {F F' : Matrix A A ℂ}

theorem ReadsFrame.placed_over (r : ReadsFrame ν c s u g F F')
    (left : F' * F = 1) (right : F * F' = 1)
    {W : Matrix Y Y K} (m : SlotLift W Z)
    (eq : m.U = ((s.retype a).reindex e).U ∧ m.V = ((s.retype a).reindex e).V) :
    Along ν (c.placedSlot e a u F F' left right).U
        (Along.SlotCoordinates.reframe m (g.reindex e)).U ∧
      Along ν (c.placedSlot e a u F F' left right).V
        (Along.SlotCoordinates.reframe m (g.reindex e)).V := by
  change Along ν _ ((g.reindex e).U * m.U) ∧ Along ν _ (m.V * (g.reindex e).V)
  rw [eq.1,eq.2]
  exact r.placed e a left right

omit [DecidableEq X] [DecidableEq Y] in
theorem turn_numbering (s : SlotLift P A) (side : Bool) :
    let lhs := ((s.oriented (!side)).retype a).reindex e
    let rhs := ((s.oriented side).transpose.retype a).reindex e
    lhs.U = rhs.U ∧ lhs.V = rhs.V := by
  cases side <;> exact ⟨rfl,rfl⟩

end Holant.Oracle.Transfer.SlotLift
