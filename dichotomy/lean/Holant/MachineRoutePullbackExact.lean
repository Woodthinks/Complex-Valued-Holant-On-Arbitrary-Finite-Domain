import Holant.MachineRouteOrientedSlotGauge

/-! Pulling back the searched slot by the same reciprocal gauge
recovers the physical slot's two rectangular matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

variable {D A K : Type} [Fintype D] [Fintype A] [Field K]
  {P : Matrix D D K} (physical searched : SlotLift P A)
  (H H' : Matrix A A K) (forward : H * H' = 1) (backward : H' * H = 1)

theorem gaugePullback_eq_physical
    (left : searched.U = physical.U * stack H' H)
    (right : searched.V = stack H H' * physical.V) :
    searched.gaugePullback H H' forward backward = physical := by
  cases physical with
  | mk pU pV pp pi =>
    cases searched with
    | mk sU sV sp si =>
      simp only [gaugePullback] at *
      congr 1
      · rw [left,Matrix.mul_assoc,stack_mul,backward,stack_one,Matrix.mul_one]
      · rw [right,← Matrix.mul_assoc,stack_mul,backward,stack_one,Matrix.one_mul]

end Holant.Oracle.Transfer.SlotLift
