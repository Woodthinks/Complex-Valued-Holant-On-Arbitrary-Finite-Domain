import Holant.MachineRouteOrientedSlotGauge

/-! The gauge at a numbered letter uses the decidable equality of
its finite ordinal. A slot can also be formed on an abstract type.
Changing the decision procedure leaves its identity matrix unchanged. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.JointFrame
open scoped Classical

variable {D A K : Type} [Fintype D] [Fintype A] [Field K] {P : Matrix D D K}

private def chosenOne (A K : Type) [Field K] (e : DecidableEq A) : Matrix A A K :=
  let _ := e
  1

omit [Fintype A] in
private theorem abstract_unit (e : DecidableEq A) {M : Matrix A A K}
    (h : M = chosenOne A K e) :
    M = chosenOne A K (fun a b => Classical.propDecidable (a = b)) := by
  rw [Subsingleton.elim e (fun a b => Classical.propDecidable (a = b))] at h
  exact h

variable [d : DecidableEq A] (s : SlotLift P A) (H H' : Matrix A A K)
  (forward : H * H' = 1) (backward : H' * H = 1)

def pullBy : SlotLift P A :=
  s.gaugePullback H H' (abstract_unit d forward) (abstract_unit d backward)

theorem pullBy_slot :
    let t := s.pullBy H H' forward backward
    s.U = t.U * stack H' H ∧ s.V = stack H H' * t.V :=
  s.gaugePullback_slot H H' (abstract_unit d forward) (abstract_unit d backward)

end Holant.Oracle.Transfer.SlotLift
