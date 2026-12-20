import Holant.ClassicalControlledClasp
import Holant.ClassicalSpreadThree

/-! The three-exchange window construction acts on every history
branch in one physical gate. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Display Slot.Spread
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} (H : Physical S) (h : History S)
  (P : Placement C D X)

include H in
omit [Fintype X] [DecidableEq X] in
theorem controls_constant {M : Op X} (available : P.Allows S M) :
    h.Controls P (fun _ => M) := by
  have gate := (h.code.one H).pair available
  rw [Display.diag_one] at gate
  have eq : Register.control h.E (fun _ => M) = (∑ j,h.E j) ⊗ₖ M := by
    ext ⟨a,x⟩ ⟨b,y⟩
    simp [Register.control,Matrix.sum_apply,Finset.sum_mul]
  rw [Controls,eq]
  exact gate

include H in
omit [Nonempty D] [Fintype X] [DecidableEq X] in
theorem controls_adjoint {M : h.J → Op X} (available : h.Controls P M) :
    h.Controls P (fun j => (M j)ᴴ) := by
  rw [Controls,← Register.control_adj _ _ h.code.sectors.adj]
  exact available.adjoint H.adjoint

include H in
theorem controls_power (M : h.J → Op X) (positive : ∀ j,(M j).PosSemidef)
    (available : h.Controls P M) (t : ℝ) :
    h.Controls P (fun j => powerAt (positive j) t) :=
  Conditional.powered H h.code.sectors positive available t

def positivePart (M : h.J → Op X) (j : h.J) : Op X :=
  powerAt (Matrix.posSemidef_self_mul_conjTranspose (M j)) (1/2)

include H in
theorem positivePart_gate (M : h.J → Op X) (available : h.Controls P M) :
    h.Controls P (positivePart h M) := by
  have squared := controls_mul h available (controls_adjoint H h P available)
  exact controls_power H h P (fun j => M j * (M j)ᴴ)
    (fun j => Matrix.posSemidef_self_mul_conjTranspose (M j)) squared (1/2)

omit [DecidableEq D] [Nonempty D] in
theorem positivePart_positive (M : h.J → Op X) (j : h.J) :
    (positivePart h M j).PosSemidef :=
  powerAt_pos (Matrix.posSemidef_self_mul_conjTranspose (M j)) (1/2)

omit [DecidableEq D] [Nonempty D] in
theorem positivePart_fixed (M : h.J → Op X) (j : h.J) (positive : (M j).PosSemidef) :
    positivePart h M j = M j := by
  unfold positivePart
  rw [powerAt_root]
  exact (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_self_mul_conjTranspose (M j)).nonneg
    positive.nonneg).mpr (by rw [positive.isHermitian.eq])

omit [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] in
theorem controls_reverse {Y : Type} [Fintype Y] [DecidableEq Y]
    (Q : Placement C D Y) {M : h.J → Op (X × Y)}
    (available : h.Controls (P.pair Q) M) :
    h.Controls (P.pair Q.dual) (fun j => Register.reverseLast (M j)) := by
  have gate := (assoc h.P P Q.dual).inverse.move
    (((assoc h.P P Q).move available).reverse)
  have eq : Register.control h.E (fun j => Register.reverseLast (M j)) =
      (Register.reverseLast ((Register.control h.E M).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
    ext ⟨a,x,y⟩ ⟨b,u,v⟩
    simp only [Register.control,Register.reverseLast,Matrix.submatrix_apply,
      Matrix.sum_apply,Matrix.kronecker_apply,Matrix.of_apply,
      Equiv.prodAssoc_symm_apply,Equiv.prodAssoc_apply]
  rw [Controls,eq]
  exact gate

include H in
theorem controls_triple {F M N : h.J → Op (X × X)} {E R : h.J → Op X}
    (hf : h.Controls (P.pair P) F) (hm : h.Controls (P.pair P) M)
    (hn : h.Controls (P.pair P) N) (he : h.Controls P E) (hr : h.Controls P R) :
    h.Controls ((P.pair P).pair P) (fun j => Slot.Spread.triple (F j) (M j) (N j) (E j) (R j)) := by
  have h1 := controls_mul h (controls_mul h hn (controls_pair H h hr he)) hn
  have h2 := controls_move h (assoc P P P) (controls_pair H h he h1)
  have h3 := controls_pair H h hm (controls_one H h P)
  have hg := controls_move h ((assoc P P P).inverse.seq ((swap P P).parallel (same P)))
    (controls_mul h (controls_mul h h3 h2) h3)
  have h4 := controls_move h (assoc P P (P.pair P)) (controls_pair H h he hg)
  have h5 := controls_pair H h hf (controls_one H h (P.pair P))
  have hc := controls_move h (Slot.Spread.move_across P (P.pair P) P)
    (controls_mul h (controls_mul h h5 h4) h5)
  have closed := controls_left h hc
  exact controls_move h (assoc P P P) closed

end Holant.Pauli.History
