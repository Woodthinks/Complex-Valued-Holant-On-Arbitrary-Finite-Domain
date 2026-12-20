import Holant.ResiduePhaseMaskRead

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


variable {ν : Descent.Place K} {g u c F F'} {s} {side actual : Bool}

theorem ReadsFrame.numbered_at (r : ReadsFrame ν c (s.oriented actual) u g F F')
    (same : side = actual)
    (eq : m.U = (((s.oriented side).retype a).reindex e).U ∧
          m.V = (((s.oriented side).retype a).reindex e).V) :
    ReadsNumbered e a g c u m F F' ν := by
  subst side
  exact r.numbered e a m eq

theorem ReadsFrame.numbered_across (r : ReadsFrame ν c (s.oriented actual) u g F F')
    (same : (!side) = actual)
    (eq : m.U = (((s.oriented side).retype a).reindex e).U ∧
          m.V = (((s.oriented side).retype a).reindex e).V) :
    ReadsNumbered e a g.dual c.transpose u.dual m F'ᵀ Fᵀ ν := by
  have h : side = (!actual) := by rw [← same,Bool.not_not]
  rw [h] at eq
  exact numbered_dual e a m s actual r eq

end Holant.Oracle.Transfer.SlotLift
