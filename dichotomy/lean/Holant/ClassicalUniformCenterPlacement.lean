import Holant.ClassicalConditionalGate
import Holant.ClassicalMirror
import Holant.ClassicalCross

/-! The RPR center operation stays on the original physical pair after
the middle two matrix legs are exchanged. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Physical
open Channel Cook.Directed

variable {C D X : Type} (P : Placement C D X)

theorem matrix_pair_center_order :
    let Q := matrices P
    Placement.Order (Q.pair Q.dual) (matrices Q) (Mixing.weave X X X X) := by
  dsimp only [matrices]
  rw [dual_pair,Conditional.double_dual]
  exact Conditional.interleave P P.dual P.dual P

end Holant.Pauli.Physical
