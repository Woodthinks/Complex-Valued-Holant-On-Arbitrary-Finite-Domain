import Holant.ClassicalUniformCenterScalarCopy
import Holant.ClassicalUniformCenterPacketCopy

/-! One guarded weave handles complete packets and scalar identity
lines on different branches.  A packet is required only on the complete
branches. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel Slot.Hilbert
open scoped Classical MatrixOrder ComplexOrder

variable {X A B I : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype I] [AddCommGroup I] [DecidableEq I]

def mixedLine (U : Matrix X (A × B) ℂ) :
    (b : Bool) → (b = true → Projective A I) → LineIndex b I → Op (X × X)
  | false, _, _ => identityLine U
  | true, T, i => packetLine U (T rfl) i

def mixedCenter (U : Matrix X (A × B) ℂ) (c : ℂ) :
    (b : Bool) → (b = true → Projective A I) → Op ((X × X) × (X × X))
  | false, _ => c • outer (space U)
  | true, T => ∑ i,outer (packetLine U (T rfl) i)

def mixedWeaveWeight (c : ℂ) : Bool → ℂ
  | false => identityWeaveWeight (A := A) (B := B) c
  | true => completeWeaveWeight (A := A) (B := B) (I := I)

omit [DecidableEq I] in
theorem mixedLine_sectors (U : Matrix X (A × B) ℂ) (isometry : Uᴴ * U = 1)
    (b : Bool) (T : b = true → Projective A I) : Conditional.Sectors (mixedLine U b T) := by
  cases b with
  | false => exact identityLine_sectors U isometry
  | true => exact packetLine_sectors U (T rfl) isometry

omit [DecidableEq I] in
theorem mixedLine_trace (U : Matrix X (A × B) ℂ) (isometry : Uᴴ * U = 1)
    (b : Bool) (T : b = true → Projective A I) (i : LineIndex b I) :
    trace (mixedLine U b T i) = 1 := by
  cases b with
  | false => exact identityLine_trace U isometry
  | true => exact packetLine_trace U (T rfl) isometry i

omit [DecidableEq I] in
theorem mixedLine_rankOne (U : Matrix X (A × B) ℂ) (isometry : Uᴴ * U = 1)
    (b : Bool) (T : b = true → Projective A I) (i : LineIndex b I) :
    ∃ (v : (X × X) → ℂ) (c : ℂ),star c = c ∧
      mixedLine U b T i = c • Matrix.vecMulVec v (star v) := by
  cases b with
  | false => exact identityLine_rankOne U isometry
  | true => exact packetLine_rankOne U (T rfl) i

omit [DecidableEq A] [DecidableEq B] [DecidableEq I] in
theorem mixedWeaveWeight_ne {c : ℂ} (live : c ≠ 0) (b : Bool) :
    mixedWeaveWeight (A := A) (B := B) (I := I) c b ≠ 0 := by
  cases b with
  | false => exact identityWeaveWeight_ne live
  | true => exact completeWeaveWeight_ne

omit [DecidableEq I] in
theorem guarded_mixed_center (U : Matrix X (A × B) ℂ) (isometry : Uᴴ * U = 1)
    (c : ℂ) (b : Bool) (T : b = true → Projective A I) :
    paired (space U) (space U) * lineWeave (mixedCenter U c b T) *
      paired (space U) (space U) = mixedWeaveWeight (A := A) (B := B) (I := I) c b •
        ∑ i,outer (mixedLine U b T i) := by
  cases b with
  | false =>
    have sum : (∑ i,outer (mixedLine U false T i)) = outer (identityLine U) := by
      change (∑ _ : Unit,outer (identityLine U)) = _
      exact Fintype.sum_unique _
    rw [sum]
    exact guarded_scalar_identity U isometry c
  | true => exact guarded_complete_packet U (T rfl) isometry

end Holant.Pauli.UniformCenter

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Slot.Hilbert UniformCenter
open scoped Classical MatrixOrder ComplexOrder

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {base : Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D X) {A B I : h.J → Type}
  [∀ j,Fintype (A j)] [∀ j,DecidableEq (A j)] [∀ j,Nonempty (A j)]
  [∀ j,Fintype (B j)] [∀ j,DecidableEq (B j)] [∀ j,Nonempty (B j)]
  [∀ j,Fintype (I j)] [∀ j,AddCommGroup (I j)] [∀ j,DecidableEq (I j)]
  (U : ∀ j,Matrix X (A j × B j) ℂ) (complete : h.J → Bool)
  (T : ∀ j,complete j = true → Projective (A j) (I j))

include H in
omit [(j : h.J) → DecidableEq (I j)] in
theorem controls_mixed_line_copy (isometry : ∀ j,(U j)ᴴ * U j = 1)
    (M : h.J → Op ((X × X) × (X × X))) (c : h.J → ℂ)
    (live : ∀ j,c j ≠ 0) (positive : ∀ j,(M j).PosSemidef)
    (centerGate : h.Controls (Physical.matrices (Physical.matrices P)) M)
    (sectorGate : h.Controls (Physical.matrices P) (fun j => space (U j)))
    (shape : ∀ j,M j = mixedCenter (U j) (c j) (complete j) (T j)) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices P)) (fun j =>
      Register.control (mixedLine (U j) (complete j) (T j))
        (mixedLine (U j) (complete j) (T j))) := by
  apply controls_guarded_weave_copy H h P (fun j => mixedLine (U j) (complete j) (T j))
    (fun j => space (U j)) M positive centerGate sectorGate
    (fun j => (space_positive (U j)).isHermitian.eq)
    (fun j => mixedLine_sectors (U j) (isometry j) (complete j) (T j))
    (fun j => mixedLine_trace (U j) (isometry j) (complete j) (T j))
    (fun j => mixedLine_rankOne (U j) (isometry j) (complete j) (T j))
    (fun j => mixedWeaveWeight (A := A j) (B := B j) (I := I j) (c j) (complete j))
    (fun j => mixedWeaveWeight_ne (live j) (complete j))
  intro j
  rw [shape j]
  exact guarded_mixed_center (U j) (isometry j) (c j) (complete j) (T j)

end Holant.Pauli.History
