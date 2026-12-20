import Holant.MachineRegisteredMaskRead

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

theorem scaled_numbered_at
    (read : ∃ r : ℂ, ∃ hr : r ≠ 0, ReadsFrame ν (c.rescale r hr) (s.oriented actual) u g F F')
    (same : side = actual)
    (eq : m.U = (((s.oriented side).retype a).reindex e).U ∧
          m.V = (((s.oriented side).retype a).reindex e).V) :
    ∃ r : ℂ, ∃ hr : r ≠ 0, ReadsNumbered e a g (c.rescale r hr) u m F F' ν := by
  obtain ⟨r,hr,w⟩ := read
  exact ⟨r,hr,w.numbered_at e a m same eq⟩

theorem scaled_numbered_across
    (read : ∃ r : ℂ, ∃ hr : r ≠ 0, ReadsFrame ν (c.rescale r hr) (s.oriented actual) u g F F')
    (same : (!side) = actual)
    (eq : m.U = (((s.oriented side).retype a).reindex e).U ∧
          m.V = (((s.oriented side).retype a).reindex e).V) :
    ∃ r : ℂ, ∃ hr : r ≠ 0, ReadsNumbered e a g.dual (c.rescale r hr).transpose u.dual m F'ᵀ Fᵀ ν := by
  obtain ⟨r,hr,w⟩ := read
  exact ⟨r,hr,w.numbered_across e a m same eq⟩

end Holant.Oracle.Transfer.SlotLift
