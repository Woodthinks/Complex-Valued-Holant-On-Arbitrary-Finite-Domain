import Holant.ClassicalControlledBlockSpan
import Holant.ClassicalHistoryFilter

/-! Produce the KMS block-span input simultaneously for every branch
of a shared, possibly singular, physical prefix density. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Mixing Physical
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D X Y Z : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D X) (Q : Placement C D Y) (T : Placement C D Z)

omit [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem controls_regroup {M : h.J → Op ((X × Y) × (X × Y))}
    (gate : h.Controls (Physical.matrices (P.pair Q)) M) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices Q))
      (fun j => (M j).submatrix (weave X X Y Y) (weave X X Y Y)) := by
  unfold Physical.matrices at gate
  rw [Physical.dual_pair] at gate
  let g := Physical.position X Y
  exact controls_move h (Placement.arrange (Physical.positions P Q)
    (weave_layout (g (false,false)) (g (false,true)) (g (true,false)) (g (true,true)))) gate

def prefixFiltered (R : h.J → Op ((X × Y) × Z)) (positive : ∀ j,(R j).PosSemidef)
    (j : h.J) : Op ((X × X) × (Y × Y)) :=
  let inv := powerAt (Channel.left_pos (positive j)) (-(1/2))
  (powerAt (History.positivity (R j) inv) 0).submatrix (weave X X Y Y) (weave X X Y Y)

omit [DecidableEq D] [Nonempty D] [DecidableEq Z] in
theorem prefixFiltered_positive (R : h.J → Op ((X × Y) × Z))
    (positive : ∀ j,(R j).PosSemidef) (j : h.J) : (prefixFiltered h R positive j).PosSemidef :=
  (powerAt_pos (History.positivity _ _) 0).submatrix _

include H in
theorem controls_prefixFiltered (R : h.J → Op ((X × Y) × Z))
    (positive : ∀ j,(R j).PosSemidef) (gate : h.Controls ((P.pair Q).pair T) R) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices Q)) (prefixFiltered h R positive) := by
  have filtered := controls_normalized_filter H h (P.pair Q) T R positive gate
  exact controls_regroup h P Q filtered

include H in
/-- One physical construction processes all branches of this fixed
prefix and returns the projection onto each branch's KMS blocks. -/
theorem controls_prefixBlockSpan (R : h.J → Op ((X × Y) × Z))
    (positive : ∀ j,(R j).PosSemidef) (gate : h.Controls ((P.pair Q).pair T) R) :
    ∃ model : h.J → Option (Channel.Blocks (X × X) (Y × Y)),
      h.Controls (Physical.matrices (Physical.matrices P)) (fun j => branchBlockSpan (model j)) ∧
      (∀ j,Sectors (branchLine (model j))) ∧
      ∀ j,branchRho (model j) =
        (trace (prefixFiltered h R positive j))⁻¹ • prefixFiltered h R positive j := by
  exact span_of_positive_controls H h (prefixFiltered h R positive)
    (prefixFiltered_positive h R positive) (controls_prefixFiltered H h P Q T R positive gate)

include H in
theorem controls_prefixBlockSpanWithCopy (R : h.J → Op ((X × Y) × Z))
    (positive : ∀ j,(R j).PosSemidef) (gate : h.Controls ((P.pair Q).pair T) R) :
    ∃ model : h.J → Option (Channel.Blocks (X × X) (Y × Y)),
      h.Controls ((Physical.matrices P).pair (Physical.matrices P))
        (fun j => Register.control (branchLine (model j)) (branchLine (model j))) ∧
      h.Controls (Physical.matrices (Physical.matrices P)) (fun j => branchBlockSpan (model j)) ∧
      (∀ j,Sectors (branchLine (model j))) ∧
      ∀ j,branchRho (model j) =
        (trace (prefixFiltered h R positive j))⁻¹ • prefixFiltered h R positive j := by
  exact span_copy_of_positive_controls H h (prefixFiltered h R positive)
    (prefixFiltered_positive h R positive) (controls_prefixFiltered H h P Q T R positive gate)

end Holant.Pauli.History
