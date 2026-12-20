import Holant.ClassicalConditionalNormalize
import Holant.ClassicalHistoryControl

/-! Physical history-controlled operations act pointwise on every branch.
The clasp construction therefore applies to all normalized branches at once. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Display
open scoped Classical Kronecker

variable {C D X Y Z : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {G : Bundle C} {S : Set (Gate G D)} (H : Physical S) (h : History S)
  {P : Placement C D X} {Q : Placement C D Y} {R : Placement C D Z}

def Controls (P : Placement C D X) (M : h.J → Op X) : Prop :=
  (h.P.pair P).Allows S (Register.control h.E M)

include H in
omit [Fintype X] in
theorem controls_one (P : Placement C D X) : h.Controls P (fun _ => 1) := by
  have one := (h.code.one H).pair (Placement.allows_one H.identity H.ports (P := P))
  rw [Display.diag_one] at one
  have eq : Register.control h.E (fun _ => (1 : Op X)) = (∑ j,h.E j) ⊗ₖ 1 := by
    ext ⟨a,x⟩ ⟨b,y⟩
    simp [Register.control,Matrix.sum_apply,Finset.sum_mul]
  rw [Controls,eq]
  exact one

omit [DecidableEq D] [Nonempty D] [DecidableEq X] in
theorem controls_mul {M N : h.J → Op X} (a : h.Controls P M) (b : h.Controls P N) :
    h.Controls P (fun j => M j * N j) := by
  have gate := a.mul b
  rw [h.code.sectors.mul] at gate
  exact gate

include H in
theorem controls_pair {M : h.J → Op X} {N : h.J → Op Y}
    (a : h.Controls P M) (b : h.Controls Q N) :
    h.Controls (P.pair Q) (fun j => M j ⊗ₖ N j) :=
  fiber H h.code.sectors a b

omit [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem controls_move {M : h.J → Op X} {e : Y ≃ X}
    (order : Placement.Order Q P e) (a : h.Controls P M) :
    h.Controls Q (fun j => (M j).submatrix e e) := by
  have gate := ((same h.P).parallel order).move a
  rw [control_move] at gate
  exact gate

omit [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem controls_left {M : h.J → Op (X × Y)} (a : h.Controls (P.pair Q) M) :
    h.Controls P (fun j => Channel.left (M j)) := by
  have gate := ((assoc h.P P Q).move a).left
  rw [control_left] at gate
  exact gate

include H in
theorem controls_clasp {M : h.J → Op (X × Y)} {N : h.J → Op (Z × Y)}
    (a : h.Controls (P.pair Q) M) (b : h.Controls (R.pair Q) N) :
    h.Controls (P.pair R) (fun j => Filtration.ReplayOp.clasp (M j) (N j)) := by
  have first := controls_move h (Slot.Spread.move_across P R Q)
    (controls_pair H h a (controls_one H h R))
  have second := controls_move h (assoc P R Q)
    (controls_pair H h (controls_one H h P) b)
  have product := controls_mul h first second
  have closed := controls_left h product
  simp only [History.clasp_eq]
  exact closed

end Holant.Pauli.History
