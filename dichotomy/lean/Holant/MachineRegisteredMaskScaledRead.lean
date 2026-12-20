import Holant.MachineRegisteredMaskFrames

set_option autoImplicit false

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Chart.Transfer Pauli.Route
open scoped Classical

variable {X A Y Z K : Type} [Fintype X] [DecidableEq X] [Fintype A]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [Field K] {P : Matrix X X K}
  (s : SlotLift P A) (e : Y ≃ X) (a : Z ≃ A)
  (g : Coordinates X K)

variable {Pc : Matrix X X ℂ} (c : SlotLift Pc A) (u : Coordinates X ℂ)
  {W : Matrix Y Y K} (m : SlotLift W Z) (F F' : Matrix A A ℂ)

/-- The physical and numbered slots can differ by a nonzero scalar. -/
abbrev ScaledReading (ν : Descent.Place K) : Prop :=
  ∃ r : ℂ, ∃ hr : r ≠ 0, ReadsNumbered e a g (c.rescale r hr) u m F F' ν

/-- The opposite end uses the dual coordinates of the scaled frame. -/
abbrev DualScaledReading (ν : Descent.Place K) : Prop :=
  ∃ r : ℂ, ∃ hr : r ≠ 0, ReadsNumbered e a g.dual (c.rescale r hr).transpose u.dual m F'ᵀ Fᵀ ν

variable {ν : Descent.Place K} {g u c F F'} {s} {side actual : Bool}

theorem scaled_reading_at
    (read : ∃ r : ℂ, ∃ hr : r ≠ 0, ReadsFrame ν (c.rescale r hr) (s.oriented actual) u g F F')
    (same : side = actual)
    (eq : m.U = (((s.oriented side).retype a).reindex e).U ∧
          m.V = (((s.oriented side).retype a).reindex e).V) :
    ScaledReading e a g c u m F F' ν :=
  scaled_numbered_at e a m read same eq

theorem scaled_reading_across
    (read : ∃ r : ℂ, ∃ hr : r ≠ 0, ReadsFrame ν (c.rescale r hr) (s.oriented actual) u g F F')
    (same : (!side) = actual)
    (eq : m.U = (((s.oriented side).retype a).reindex e).U ∧
          m.V = (((s.oriented side).retype a).reindex e).V) :
    DualScaledReading e a g c u m F F' ν :=
  scaled_numbered_across e a m read same eq

end Holant.Oracle.Transfer.SlotLift
