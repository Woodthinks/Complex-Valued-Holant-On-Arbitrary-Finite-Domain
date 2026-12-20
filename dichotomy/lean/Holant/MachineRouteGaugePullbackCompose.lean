import Holant.MachineRouteOrientedSlotGauge
import Holant.MachineRouteBridgeGauge

/-! A physical slot pullback can absorb the native-to-book unit gauge
without choosing a new searched frame. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Weyl Oracle.Chart.Transfer Oracle.Chart.JointFrame
open scoped Classical

variable {X A K : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Field K]
  {P : Matrix X X K} (s : SlotLift P A)

omit [DecidableEq X] in
/-- The row's native unit and searched joint gauge combine in the same
order as the projective column factorization. -/
theorem gaugePullback_compose (F Fback D Dback : Matrix A A K)
    (ff : F * Fback = 1) (fb : Fback * F = 1)
    (dd : D * Dback = 1) (db : Dback * D = 1) :
    let first := s.gaugePullback F Fback (recode_inverse ff) (recode_inverse fb)
    let base := first.gaugePullback D Dback (recode_inverse dd) (recode_inverse db)
    s.U = base.U * between (Dback * Fback) (F * D) ∧
      s.V = between (F * D) (Dback * Fback) * base.V := by
  let first := s.gaugePullback F Fback (recode_inverse ff) (recode_inverse fb)
  let base := first.gaugePullback D Dback (recode_inverse dd) (recode_inverse db)
  have outer := s.gaugePullback_slot F Fback (recode_inverse ff) (recode_inverse fb)
  have inner := first.gaugePullback_slot D Dback (recode_inverse dd) (recode_inverse db)
  change s.U = base.U * between (Dback * Fback) (F * D) ∧
    s.V = between (F * D) (Dback * Fback) * base.V
  constructor
  · rw [outer.1,inner.1,Matrix.mul_assoc,stack_mul]
    rfl
  · rw [outer.2,inner.2,← Matrix.mul_assoc,stack_mul]
    rfl

end Holant.Oracle.Transfer.SlotLift
