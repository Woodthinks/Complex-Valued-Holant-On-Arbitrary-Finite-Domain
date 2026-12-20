import Holant.ClassicalUniformCenterPhysical
import Holant.ClassicalSectorPowerScaling

/-! The RPR operation on a physical slot guards its rearranged range
by the same slot projector on both matrix indices. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

def guardedRearrange (sector : Op (X × X)) (P : Op ((X × X) × (X × X))) :=
  let G := paired sector sector
  G * rearrange P * G

def guardedRangeGram (sector : Op (X × X)) (P : Op ((X × X) × (X × X))) :=
  guardedRearrange sector P * (guardedRearrange sector P)ᴴ

def oneSidedGuardGram (sector : Op (X × X)) (P : Op ((X × X) × (X × X))) :=
  let G := paired sector sector
  Gᴴ * rangeGram P * G

omit [DecidableEq X] in
theorem oneSidedGuardGram_positive (sector : Op (X × X)) (P : Op ((X × X) × (X × X))) :
    (oneSidedGuardGram sector P).PosSemidef :=
  (rangeGram_positive P).conjTranspose_mul_mul_same (paired sector sector)

omit [DecidableEq X] in
theorem guardedRangeGram_positive (sector : Op (X × X)) (P : Op ((X × X) × (X × X))) :
    (guardedRangeGram sector P).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (guardedRearrange sector P)

theorem guardSupports_eq_of_scalar (sector : Op (X × X)) (P : Op ((X × X) × (X × X)))
    {c : ℂ} (live : c ≠ 0) (equal : oneSidedGuardGram sector P = c • guardedRangeGram sector P) :
    powerAt (oneSidedGuardGram_positive sector P) 0 =
      powerAt (guardedRangeGram_positive sector P) 0 := by
  have positive : (c • guardedRangeGram sector P).PosSemidef := by
    rw [← equal]
    exact oneSidedGuardGram_positive sector P
  have same := History.power_eq (oneSidedGuardGram_positive sector P) positive equal 0
  exact same.trans (Pauli.powerAt_zero_smul (guardedRangeGram_positive sector P) live positive)

def guardedRangeSupport (sector : Op (X × X)) (P : Op ((X × X) × (X × X))) :=
  powerAt (guardedRangeGram_positive sector P) 0

def guardedCenterGram (sector : Op (X × X)) (P : Op ((X × X) × (X × X))) :=
  (guardedRangeSupport sector P)ᴴ * P * guardedRangeSupport sector P

theorem guardedCenterGram_positive (sector : Op (X × X)) {P : Op ((X × X) × (X × X))}
    (positive : P.PosSemidef) : (guardedCenterGram sector P).PosSemidef :=
  positive.conjTranspose_mul_mul_same (guardedRangeSupport sector P)

def guardedCenter (sector : Op (X × X)) (P : Op ((X × X) × (X × X)))
    (positive : P.PosSemidef) := powerAt (guardedCenterGram_positive sector positive) 0

end Holant.Pauli.UniformCenter

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional UniformCenter
open scoped Classical MatrixOrder ComplexOrder

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {base : Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D X) (M : h.J → Op ((X × X) × (X × X)))
  (sector : h.J → Op (X × X))

include H in
/-- Each RPR support power is performed on the same guarded physical
slot, uniformly over every branch of the history. -/
theorem controls_guarded_center (positive : ∀ j,(M j).PosSemidef)
    (available : h.Controls (Physical.matrices (Physical.matrices P)) M)
    (guardedGate : h.Controls (Physical.matrices (Physical.matrices P))
      (fun j => guardedRearrange (sector j) (M j))) :
    h.Controls (Physical.matrices (Physical.matrices P))
      (fun j => guardedCenter (sector j) (M j) (positive j)) := by
  let Q := Physical.matrices P
  have filtered := controls_mul h guardedGate
    (controls_adjoint H h (Physical.matrices Q) guardedGate)
  have support : h.Controls (Physical.matrices (Physical.matrices P))
      (fun j => guardedRangeSupport (sector j) (M j)) :=
    controls_power H h (Physical.matrices Q) _
      (fun j => guardedRangeGram_positive (sector j) (M j)) filtered 0
  have sandwich := controls_mul h
    (controls_mul h (controls_adjoint H h (Physical.matrices Q) support) available) support
  exact controls_power H h (Physical.matrices Q) _
    (fun j => guardedCenterGram_positive (sector j) (positive j)) sandwich 0

include H in
/-- If the two guard placements have the same image, only the
one-sided Gram needs to be built physically. -/
theorem controls_guarded_center_of_support (positive : ∀ j,(M j).PosSemidef)
    (available : h.Controls (Physical.matrices (Physical.matrices P)) M)
    (sectorGate : h.Controls (Physical.matrices P) sector)
    (hermitian : ∀ j,(sector j)ᴴ = sector j)
    (sameSupport : ∀ j,powerAt (oneSidedGuardGram_positive (sector j) (M j)) 0 =
      guardedRangeSupport (sector j) (M j)) :
    h.Controls (Physical.matrices (Physical.matrices P))
      (fun j => guardedCenter (sector j) (M j) (positive j)) := by
  let Q := Physical.matrices P
  have gram := controls_gram H h Q Q.dual available (fun j => (positive j).isHermitian)
  have order := Physical.matrix_pair_center_order P
  have weave : (centerWeave : Equiv.Perm ((X × X) × (X × X))) = Mixing.weave X X X X := by
    apply Equiv.ext
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    rfl
  rw [← weave] at order
  have rearranged := controls_move h order gram
  have rangeGate : h.Controls (Physical.matrices (Physical.matrices P))
      (fun j => rangeGram (M j)) := by
    simp only [rangeGram_network]
    exact rearranged
  have guard := controls_coupled H h Q sectorGate hermitian
  have filtered := controls_mul h (controls_mul h
    (controls_adjoint H h (Physical.matrices Q) guard) rangeGate) guard
  have first := controls_power H h (Physical.matrices Q) _
    (fun j => oneSidedGuardGram_positive (sector j) (M j)) filtered 0
  have support : h.Controls (Physical.matrices (Physical.matrices P))
      (fun j => guardedRangeSupport (sector j) (M j)) := by
    have eq : (fun j => powerAt (oneSidedGuardGram_positive (sector j) (M j)) 0) =
        (fun j => guardedRangeSupport (sector j) (M j)) := funext sameSupport
    rw [eq] at first
    exact first
  have sandwich := controls_mul h
    (controls_mul h (controls_adjoint H h (Physical.matrices Q) support) available) support
  exact controls_power H h (Physical.matrices Q) _
    (fun j => guardedCenterGram_positive (sector j) (positive j)) sandwich 0

end Holant.Pauli.History
