import Holant.MachineRegisteredBond

/-! The numerical nontrivial-slot guard is the physical dimension test
when the characteristic exceeds the slot size. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Oracle.Transfer
open Matrix
open scoped Classical

variable {A K : Type} [Fintype A] [Nonempty A] [DecidableEq A] [Field K]
  {p : ℕ} [CharP K p]

theorem identity_trace_ne_one_iff (large : Fintype.card A < p) :
    Matrix.trace (1 : Matrix A A K) ≠ 1 ↔ 1 < Fintype.card A := by
  constructor
  · intro nontrivial
    by_contra no
    have card : Fintype.card A = 1 := by
      have positive : 0 < Fintype.card A := Fintype.card_pos
      omega
    apply nontrivial
    rw [Matrix.trace_one,card,Nat.cast_one]
  · intro dim
    exact projector_trace_ne_one (1 : Matrix A A K) 1 (by simp) (by simp) dim large

end Holant.Oracle.Transfer
