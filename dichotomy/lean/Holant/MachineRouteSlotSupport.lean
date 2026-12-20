import Holant.MachineRouteJointSlotVisits

/-! A real slot lift supplies a nonzero idempotent route support
when the characteristic exceeds the squared native slot dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix ClassicalSum.Cycle.Transition
open scoped Classical

variable {X A K : Type} [Fintype X] [Fintype A] [Nonempty A]
  [Field K] {p : ℕ} [CharP K p] {P : Matrix X X K} (s : SlotLift P A)

include s in
theorem support_of_large (large : Fintype.card A ^ 2 < p) : Support P := by
  constructor
  · rw [← s.project]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc s.V s.U,s.inverse,Matrix.one_mul]
  · intro zero
    have trace : P.trace = (Fintype.card (A × A) : K) := by
      rw [← s.project,Matrix.trace_mul_comm,s.inverse,Matrix.trace_one]
    have numeric : (Fintype.card (A × A) : K) = 0 := trace.symm.trans zero
    have pos : 0 < Fintype.card (A × A) := Fintype.card_pos
    have bound : Fintype.card (A × A) < p := by
      simpa [Fintype.card_prod,pow_two] using large
    exact bound.not_ge (Nat.le_of_dvd pos ((CharP.cast_eq_zero_iff K p _).mp numeric))

end Holant.Oracle.Transfer.SlotLift
