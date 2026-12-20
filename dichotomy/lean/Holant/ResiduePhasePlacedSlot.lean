import Holant.ResiduePhaseBridge
import Holant.ClassicalRoutePrimalLifts
import Holant.MachineRouteSlotOrientation
/-! A rectangular specialization is stable under the independent letter
and outer numberings of an actual visit. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Chart.Transfer Pauli.Route
open scoped Classical

variable {X A B Y Z K : Type} [Fintype X] [DecidableEq X] [Fintype A] [Fintype B]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [Field K] {P Q : Matrix X X K}
  (s : SlotLift P A) (t : SlotLift Q B) (e : Y ≃ X) (a : Z ≃ A) (b : Z ≃ B)
  (g h : Coordinates X K)


theorem placedSlot_matrices (F F' : Matrix A A K) (left : F' * F = 1) (right : F * F' = 1) :
    (s.placedSlot e a g F F' left right).U =
      ((g.U * s.U) * between F' F).submatrix e (a.prodCongr a) ∧
    (s.placedSlot e a g F F' left right).V =
      (between F F' * (s.V * g.V)).submatrix (a.prodCongr a) e := by
  constructor
  · change (g.U.submatrix e e * s.U.submatrix e (a.prodCongr a)) *
      (between F' F).submatrix (a.prodCongr a) (a.prodCongr a) = _
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  · change (between F F').submatrix (a.prodCongr a) (a.prodCongr a) *
      (s.V.submatrix (a.prodCongr a) e * g.V.submatrix e e) = _
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

theorem numberedSlot_matrices :
    (s.numberedSlot e a g).U = (g.U * s.U).submatrix e (a.prodCongr a) ∧
    (s.numberedSlot e a g).V = (s.V * g.V).submatrix (a.prodCongr a) e := by
  constructor
  · change g.U.submatrix e e * s.U.submatrix e (a.prodCongr a) = _
    rw [Matrix.submatrix_mul_equiv]
  · change s.V.submatrix (a.prodCongr a) e * g.V.submatrix e e = _
    rw [Matrix.submatrix_mul_equiv]

variable {Pc : Matrix X X ℂ} (c : SlotLift Pc A) (u : Coordinates X ℂ) {ν : Descent.Place K}

theorem placedSlot_along (F F' : Matrix A A ℂ) (left : F' * F = 1) (right : F * F' = 1)
    (fwd : Along ν ((u.U * c.U) * between F' F) (g.U * s.U))
    (rev : Along ν (between F F' * (c.V * u.V)) (s.V * g.V)) :
    Along ν (c.placedSlot e a u F F' left right).U (s.numberedSlot e a g).U ∧
      Along ν (c.placedSlot e a u F F' left right).V (s.numberedSlot e a g).V := by
  have l := c.placedSlot_matrices e a u F F' left right
  have r := s.numberedSlot_matrices e a g
  rw [l.1,l.2,r.1,r.2]
  exact ⟨fwd.submatrix _ _,rev.submatrix _ _⟩

end Holant.Oracle.Transfer.SlotLift
