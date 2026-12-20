import Holant.MachineRouteJointSlotVisits
import Holant.ClassicalRouteReciprocalScale

/-! The normalization of each rectangular slot can be chosen
independently in a pure route transition. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix ClassicalSum.Cycle.Transition
open scoped Classical

variable {X A B K : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [Fintype B] [Field K]
  {P Q : Matrix X X K} (s : SlotLift P A) (t : SlotLift Q B)

/-- Change a slot's normalization without changing its projector. -/
def rescale (c : K) (live : c ≠ 0) : SlotLift P A where
  U := c • s.U
  V := c⁻¹ • s.V
  project := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ live,one_smul,s.project]
  inverse := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ live,one_smul,s.inverse]

omit [DecidableEq X] in
theorem bridge_rescale (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (M : Matrix A B K) (N : Matrix B A K) :
    (s.rescale a ha).bridge (t.rescale b hb) M N =
      (a * b⁻¹) • s.bridge t M N := by
  simp only [bridge,rescale,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_comm b⁻¹ a]

omit [DecidableEq X] in
/-- Both directed bridge scalars cancel in the complete transition. -/
theorem transition_rescale (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (M : Matrix A B K) (N : Matrix B A K) :
    C ((s.rescale a ha).bridge (t.rescale b hb) M N)
      ((t.rescale b hb).bridge (s.rescale a ha) N M) =
      C (s.bridge t M N) (t.bridge s N M) := by
  rw [bridge_rescale,bridge_rescale]
  have inv : b * a⁻¹ = (a * b⁻¹)⁻¹ := by
    field_simp [ha,hb]
  rw [inv]
  exact C_reciprocal_scale _ _ _ (mul_ne_zero ha (inv_ne_zero hb))

end Holant.Oracle.Transfer.SlotLift
