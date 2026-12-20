import Holant.MachineRegisteredRankRead
import Holant.MachineTables
import Holant.ClassicalUniformPrefixProduction

/-! A fixed prefix flag is computable from the six bounded support
dimensions appearing in its rank conditions. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Pauli.Change
open scoped Classical

variable {I X : Type} [Fintype I] [DecidableEq I] {enc : X → Word}
  (ranks : X → Ranks I) (j i : I) (s : Finset I)

theorem prefix_flag_read
    (dim : Counts enc (fun x => (ranks x).dim j))
    (old : Counts enc (fun x => (ranks x).rank s))
    (oldWith : Counts enc (fun x => (ranks x).rank (insert j s)))
    (next : Counts enc (fun x => (ranks x).rank (insert i s)))
    (nextWith : Counts enc (fun x => (ranks x).rank (insert j (insert i s))))
    (single : Counts enc (fun x => (ranks x).rank {i}))
    (singleWith : Counts enc (fun x => (ranks x).rank (insert j {i}))) :
    Tests enc (fun x => decide (1 < (ranks x).dim j ∧
      (ranks x).independent j s ∧ (ranks x).dependent j (insert i s) ∧
      (ranks x).independent j {i})) := by
  have nontrivial := (Unary.const enc 1).lt dim
  have independent := oldWith.eq (dim.mul old)
  have dependent := next.eq (dim.mul nextWith)
  have paired := singleWith.eq (dim.mul single)
  apply Known.decide
  exact nontrivial.and (independent.and (dependent.and paired))

end Holant.Oracle.Chart.RegisteredArithmetic
