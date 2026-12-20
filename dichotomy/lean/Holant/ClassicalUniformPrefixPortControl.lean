import Holant.ClassicalUniformPrefixPortSupport
import Holant.ClassicalMirror

/-! Reordering two matrix wires and tracing the spectators realizes
the port read at a fixed common history. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Mixing Physical Slot.Hilbert
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D X Y Z : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  {P : Placement C D X} {Q : Placement C D Y} {T : Placement C D Z}
  {e : X × Y ≃ Z}

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] in
theorem matrixIndex_order (order : Placement.Order (P.pair Q) T e) :
    Placement.Order ((Physical.matrices P).pair (Physical.matrices Q))
      (Physical.matrices T) (matrixIndex e) := by
  have regroup : Placement.Order ((Physical.matrices P).pair (Physical.matrices Q))
      (Physical.matrices (P.pair Q)) (weave X X Y Y) := by
    unfold Physical.matrices
    rw [Physical.dual_pair]
    let g := Physical.position X Y
    exact Placement.arrange (Physical.positions P Q)
      (weave_layout (g (false,false)) (g (false,true)) (g (true,false)) (g (true,true)))
  exact regroup.seq (order.parallel (Conditional.dual_order order))

include H in
omit [DecidableEq Y] [Fintype Z] [DecidableEq Z] in
theorem controls_portSupport (order : Placement.Order (P.pair Q) T e)
    {M : h.J → Op ((Z × Z) × (Z × Z))}
    (positive : ∀ z,(M z).PosSemidef)
    (gate : h.Controls (Physical.matrices (Physical.matrices T)) M) :
    h.Controls (Physical.matrices (Physical.matrices P)) (fun z => portSupport e (positive z)) := by
  have moved := controls_move h (matrixIndex_order (matrixIndex_order order)) gate
  have read : h.Controls (Physical.matrices (Physical.matrices P)) (fun z => portRead e (M z)) :=
    controls_left h moved
  exact controls_power H h _ _ (fun z => portRead_positive e (positive z)) read 0

end Holant.Pauli.History
