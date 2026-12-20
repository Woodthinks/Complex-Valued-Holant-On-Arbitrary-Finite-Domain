import Holant.MachineTerminalJointFrame

/-! The rowFrame cancels inside the native gauge, leaving precisely
the local diagonal unit on a physical slot. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical

variable {D A K : Type} [Fintype A] [Field K]

theorem native_slot_gauge_forward
    (U : Matrix D (A × A) K) (X Y H Hback : Matrix A A K)
    (inverse : X * Y = 1) :
    (U * stack X Y) * stack (Y * Hback) (H * X) = U * stack Hback H := by
  rw [Matrix.mul_assoc,stack_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc X Y Hback,inverse,Matrix.one_mul,Matrix.mul_one]

theorem native_slot_gauge_backward
    (V : Matrix (A × A) D K) (X Y H Hback : Matrix A A K)
    (inverse : X * Y = 1) :
    stack (H * X) (Y * Hback) * (stack Y X * V) = stack H Hback * V := by
  rw [← Matrix.mul_assoc,stack_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc X Y Hback,inverse,Matrix.mul_one,Matrix.one_mul]

end Holant.Oracle.Chart.JointFrame
