import Holant.MachineRouteJointSlotVisits

/-! A rectangular sector frame determines a route slot directly, with
its projector expressed in the same matrix coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl Oracle.Transfer
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]

def frameRouteSlot (U : Matrix D (Word A) K) (V : Matrix (Word A) D K)
    (inverse : V * U = 1) (i : I) (unit : (Fintype.card (Rest A i) : K) ≠ 0) :
    SlotLift (stack U V * canonicalSlot (A := A) i * stack V U) (A i) where
  U := stack U V * slotEmbedding i
  V := slotReadback i * stack V U
  project := by simp only [canonicalSlot,Matrix.mul_assoc]
  inverse := by
    have gram : slotReadback (A := A) (K := K) i * slotEmbedding (A := A) (K := K) i = 1 := by
      rw [slotReadback,Matrix.smul_mul,slotEmbedding_gram,smul_smul,inv_mul_cancel₀ unit,one_smul]
    have middle : stack V U * stack U V = 1 := by rw [stack_mul,inverse,stack_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (stack V U) (stack U V),middle,Matrix.one_mul,gram]

end Holant.Oracle.Chart.JointFrame
