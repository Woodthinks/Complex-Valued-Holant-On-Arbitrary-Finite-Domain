import Holant.ClassicalControlledBlockCopy
import Holant.ClassicalControlledGram

/-! The positive test is applied separately to every value of the
same physical history; the resulting block copy remains one gate. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional
open scoped Classical MatrixOrder ComplexOrder

variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {base : Bundle C} {S : Set (Gate base D)} {P : Placement C D X} {Q : Placement C D Y}
  (H : Physical S) (h : History S)

include H in
/-- Every nonzero branch of one positive controlled matrix passes the
physical matched test, without selecting the branch in the gate. -/
theorem controls_matched_branches (W : h.J → Op (X × Y))
    (positive : ∀ j,(W j).PosSemidef) (gate : h.Controls (P.pair Q) W) :
    ∀ j,W j = 0 ∨ ∃ (c : ℂ) (B : Channel.Blocks X Y),c ≠ 0 ∧ B.rho = c • W j := by
  intro j
  by_cases zero : W j = 0
  · exact Or.inl zero
  · let selected : History S := { h with val := j }
    have available : selected.Has (P.pair Q) (W j) := ⟨W,gate,rfl⟩
    obtain ⟨c,live,B,eq⟩ := available.pass H (positive j) zero
    exact Or.inr ⟨c,B,live,eq⟩

include H in
theorem copy_of_positive_controls (W : h.J → Op (X × Y))
    (positive : ∀ j,(W j).PosSemidef) (gate : h.Controls (P.pair Q) W) :
    ∃ model : h.J → Option (Channel.Blocks X Y),
      h.Controls (P.pair P)
        (fun j => Register.control (branchLine (model j)) (branchLine (model j))) ∧
      (∀ j,Sectors (branchLine (model j))) ∧
      ∀ j,branchRho (model j) = (trace (W j))⁻¹ • W j :=
  copy_of_matched_branches H h W positive gate (controls_matched_branches H h W positive gate)

/-- The Gram of the reshuffled block-copy matrix has the span of the
vectorized block projections as its support. -/
def branchBlockGram (model : Option (Channel.Blocks X Y)) : Op (X × X) :=
  let copy := Register.control (branchLine model) (branchLine model)
  network copy * (network copy)ᴴ

def branchBlockSpan (model : Option (Channel.Blocks X Y)) : Op (X × X) :=
  powerAt (Matrix.posSemidef_self_mul_conjTranspose (network
    (Register.control (branchLine model) (branchLine model)))) 0

omit [DecidableEq X] [DecidableEq Y] in
theorem copy_hermitian (model : Option (Channel.Blocks X Y)) :
    (Register.control (branchLine model) (branchLine model)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Register.control_adj _ _ (branchLine_sectors model).adj]
  simp only [(branchLine_sectors model).adj]

include H in
/-- A single support-power operation converts the common block copy
into a common projection onto the span needed as the RPR input. -/
theorem span_of_positive_controls (W : h.J → Op (X × Y))
    (positive : ∀ j,(W j).PosSemidef) (gate : h.Controls (P.pair Q) W) :
    ∃ model : h.J → Option (Channel.Blocks X Y),
      h.Controls (Physical.matrices P) (fun j => branchBlockSpan (model j)) ∧
      (∀ j,Sectors (branchLine (model j))) ∧
      ∀ j,branchRho (model j) = (trace (W j))⁻¹ • W j := by
  obtain ⟨model,copy,sectors,rho⟩ := copy_of_positive_controls H h W positive gate
  have gram := controls_gram H h P P copy (fun j => copy_hermitian (model j))
  have span := controls_power H h (Physical.matrices P) (fun j => branchBlockGram (model j))
    (fun j => Matrix.posSemidef_self_mul_conjTranspose _) gram 0
  exact ⟨model,span,sectors,rho⟩

include H in
theorem span_copy_of_positive_controls (W : h.J → Op (X × Y))
    (positive : ∀ j,(W j).PosSemidef) (gate : h.Controls (P.pair Q) W) :
    ∃ model : h.J → Option (Channel.Blocks X Y),
      h.Controls (P.pair P)
        (fun j => Register.control (branchLine (model j)) (branchLine (model j))) ∧
      h.Controls (Physical.matrices P) (fun j => branchBlockSpan (model j)) ∧
      (∀ j,Sectors (branchLine (model j))) ∧
      ∀ j,branchRho (model j) = (trace (W j))⁻¹ • W j := by
  obtain ⟨model,copy,sectors,rho⟩ := copy_of_positive_controls H h W positive gate
  have gram := controls_gram H h P P copy (fun j => copy_hermitian (model j))
  have span := controls_power H h (Physical.matrices P) (fun j => branchBlockGram (model j))
    (fun j => Matrix.posSemidef_self_mul_conjTranspose _) gram 0
  exact ⟨model,copy,span,sectors,rho⟩

end Holant.Pauli.History
