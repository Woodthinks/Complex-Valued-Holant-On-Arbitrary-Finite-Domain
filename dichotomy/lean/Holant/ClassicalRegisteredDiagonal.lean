import Holant.ClassicalRegisteredWire
import Holant.ClassicalUniformCenterMatrixUnits
import Holant.MachineFuseMirror

/-! The Pauli measurement and the scalar measurement use the same
permutation of the two matrix indices. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Cook.Directed Conditional
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y A B I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype I] [AddCommGroup I]
  (e : X ≃ Y) (U : Matrix X (A × B) ℂ) (T : Projective A I)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty A] [Nonempty B] in
theorem turned_unit (p : A × A) :
    outer (Slot.action (Sites.reverse e U) (Splitting.unit p.swap)) =
      (outer (Slot.action U (Splitting.unit p))).submatrix (packedTurn e).symm (packedTurn e).symm := by
  have tr : (Splitting.unit p)ᵀ = Splitting.unit p.swap := by
    simp [Splitting.unit,Matrix.transpose_single]
  rw [← tr,History.mirror_action,outer_mirror]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty A] [Nonempty B] in
theorem turned_space :
    space (Sites.reverse e U) = (space U).submatrix (packedTurn e).symm (packedTurn e).symm := by
  rw [space_matrix_units,space_matrix_units,← (Equiv.prodComm A A).sum_comp]
  ext p q
  simp only [Matrix.smul_apply,Matrix.submatrix_apply,Matrix.sum_apply]
  apply congrArg ((factor B * factor B) • ·)
  apply Finset.sum_congr rfl
  intro a _
  exact congrFun (congrFun (turned_unit e U a) p) q

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty A] [Nonempty B] in
theorem turned_scalar :
    scalarSlotCenter (Sites.reverse e U) =
      mirror (packedTurn (packedTurn e)) (scalarSlotCenter U) := by
  rw [scalarSlotCenter,scalarSlotCenter,turned_space,mirror_smul,
    mirror_outer (packedTurn e) (space U) (space_positive U).isHermitian.eq]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty A] [Nonempty B] in
theorem turned_packet (i : I) :
    packetLine (Sites.reverse e U) T.transposed i =
      (packetLine U T i).submatrix (packedTurn e).symm (packedTurn e).symm := by
  rw [packetLine_formula,packetLine_formula,Projective.transposed_U,
    History.mirror_action,outer_mirror]
  rfl

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem turned_diagonal (iso : Uᴴ * U = 1) :
    (∑ i,outer (packetLine (Sites.reverse e U) T.transposed i)) =
      mirror (packedTurn (packedTurn e)) (∑ i,outer (packetLine U T i)) := by
  rw [← mirror_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [turned_packet,mirror_outer _ _ ((packetLine_sectors U T iso).adj i)]

end Holant.Pauli.Slot.Hilbert
