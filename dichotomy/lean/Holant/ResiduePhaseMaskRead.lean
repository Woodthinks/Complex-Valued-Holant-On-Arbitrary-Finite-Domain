import Holant.ResiduePhaseMasks

/-! Numbered endpoint readings remember the physical lift, so the same
pair of representatives is used in the two directions of a visit. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Chart.Transfer Pauli.Route
open scoped Classical

variable {X A B Y Z K : Type} [Fintype X] [DecidableEq X] [Fintype A] [Fintype B]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [Field K] {P Q : Matrix X X K}
  (s : SlotLift P A) (t : SlotLift Q B) (e : Y ≃ X) (a : Z ≃ A) (b : Z ≃ B)
  (g h : Coordinates X K)


variable {Pc : Matrix X X ℂ} (c : SlotLift Pc A) (u : Coordinates X ℂ)
  {W : Matrix Y Y K} (m : SlotLift W Z) (F F' : Matrix A A ℂ)

def ReadsNumbered (ν : Descent.Place K) : Prop :=
  ∀ (left : F' * F = 1) (right : F * F' = 1),
    Along ν (c.placedSlot e a u F F' left right).U
        (Along.SlotCoordinates.reframe m (g.reindex e)).U ∧
      Along ν (c.placedSlot e a u F F' left right).V
        (Along.SlotCoordinates.reframe m (g.reindex e)).V

variable {ν : Descent.Place K} {g u c F F'}

theorem ReadsFrame.numbered {s : SlotLift P A} (r : ReadsFrame ν c s u g F F')
    (eq : m.U = ((s.retype a).reindex e).U ∧ m.V = ((s.retype a).reindex e).V) :
    ReadsNumbered e a g c u m F F' ν := fun l d => r.placed_over e a l d m eq

theorem numbered_dual (s : SlotLift P A) (side : Bool)
    (r : ReadsFrame ν c (s.oriented side) u g F F')
    (eq : m.U = (((s.oriented (!side)).retype a).reindex e).U ∧
          m.V = (((s.oriented (!side)).retype a).reindex e).V) :
    ReadsNumbered e a g.dual c.transpose u.dual m F'ᵀ Fᵀ ν := by
  have h := turn_numbering e a s side
  exact r.transpose.numbered e a m ⟨eq.1.trans h.1,eq.2.trans h.2⟩

end Holant.Oracle.Transfer.SlotLift
