import Holant.ClassicalUniformCenterWeave
import Holant.ClassicalControlledGram
import Holant.ClassicalUniformCenterPlacement

/-! Produce the uniform RPR center on the original physical placement,
using one history-controlled gate for all branches. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional UniformCenter
open scoped Classical MatrixOrder ComplexOrder

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} (H : Physical S) (h : History S)
  (Q : Placement C D (X × X))
  (order : Placement.Order (Q.pair Q.dual) (Physical.matrices Q) centerWeave)

include H order in
theorem controls_uniform_center (M : h.J → Op ((X × X) × (X × X)))
    (positive : ∀ j,(M j).PosSemidef) (available : h.Controls (Q.pair Q.dual) M) :
    h.Controls (Q.pair Q.dual) (fun j => UniformCenter.center (M j) (positive j)) := by
  have gram := controls_gram H h Q Q.dual available (fun j => (positive j).isHermitian)
  have rearranged := controls_move h order gram
  have rangeGate : h.Controls (Q.pair Q.dual) (fun j => UniformCenter.rangeGram (M j)) := by
    simpa only [UniformCenter.rangeGram_network] using rearranged
  have support : h.Controls (Q.pair Q.dual) (fun j => UniformCenter.rangeSupport (M j)) :=
    controls_power H h (Q.pair Q.dual) (fun j => UniformCenter.rangeGram (M j))
      (fun j => UniformCenter.rangeGram_positive (M j)) rangeGate 0
  have sandwich := controls_mul h
    (controls_mul h (controls_adjoint H h (Q.pair Q.dual) support) available) support
  exact controls_power H h (Q.pair Q.dual) (fun j => UniformCenter.centerGram (M j))
    (fun j => UniformCenter.centerGram_positive (positive j)) sandwich 0

include H in
/-- The required weave order is the canonical placement order of the
two matrix wires, so no external alignment certificate is needed. -/
theorem controls_uniform_center_on_matrix (P : Placement C D X)
    (M : h.J → Op ((X × X) × (X × X)))
    (positive : ∀ j,(M j).PosSemidef)
    (available : h.Controls ((Physical.matrices P).pair (Physical.matrices P).dual) M) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices P).dual)
      (fun j => UniformCenter.center (M j) (positive j)) := by
  have weave : (centerWeave : Equiv.Perm ((X × X) × (X × X))) = Mixing.weave X X X X := by
    apply Equiv.ext
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    rfl
  have order := Physical.matrix_pair_center_order P
  rw [← weave] at order
  exact controls_uniform_center H h (Physical.matrices P) order M positive available

end Holant.Pauli.History
