import Holant.ClassicalUniformCenterGuardCopy
import Holant.ClassicalUniformCenterSlotScalar
import Holant.ClassicalUniformCenterSelectedCopy

/-! Assemble both proper-block branches into one history-controlled
physical line copy. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional UniformCenter Slot.Hilbert
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {base : Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D X)
  {A B I : h.J → Type}
  [∀ j,Fintype (A j)] [∀ j,DecidableEq (A j)] [∀ j,Nonempty (A j)]
  [∀ j,Fintype (B j)] [∀ j,DecidableEq (B j)] [∀ j,Nonempty (B j)]
  [∀ j,Fintype (I j)] [∀ j,AddCommGroup (I j)] [∀ j,DecidableEq (I j)]
  (U : ∀ j,Matrix X (A j × B j) ℂ) (T : ∀ j,Projective (A j) (I j))
  (complete : h.J → Bool)

def selectedPacketLine (j : h.J) : LineIndex (complete j) (I j) → Op (X × X) :=
  selectedLine (complete j) (packetLine (U j) (T j)) (packetLine (U j) (T j) 0)

include H in
omit [(j : h.J) → DecidableEq (I j)] in
theorem controls_packet_line_copy
    (isometry : ∀ j,(U j)ᴴ * U j = 1)
    (M : h.J → Op ((X × X) × (X × X)))
    (centerPositive : ∀ j,(M j).PosSemidef)
    (centerGate : h.Controls (Physical.matrices (Physical.matrices P)) M)
    (sectorGate : h.Controls (Physical.matrices P) (fun j => space (U j)))
    (centerShape : ∀ j,M j = cornerState (packetLine (U j) (T j))
      (Fintype.card (I j) : ℂ)⁻¹ (complete j)) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices P)) (fun j =>
      Register.control (selectedPacketLine h U T complete j) (selectedPacketLine h U T complete j)) := by
  let line := selectedPacketLine h U T complete
  have sectors (j : h.J) : Sectors (line j) := by
    have all := packetLine_sectors (U j) (T j) (isometry j)
    unfold line selectedPacketLine
    cases complete j with
    | false =>
      change Sectors (fun _ : Unit => packetLine (U j) (T j) 0)
      exact ⟨fun _ => all.adj 0,fun _ => all.idem 0,
        fun x y ne => (ne (Subsingleton.elim x y)).elim,fun _ => all.live 0⟩
    | true =>
      change Sectors (packetLine (U j) (T j))
      exact all
  have trace (j : h.J) (i : LineIndex (complete j) (I j)) : Matrix.trace (line j i) = 1 := by
    revert i
    unfold line selectedPacketLine
    cases complete j <;> intro i
    · exact packetLine_trace (U j) (T j) (isometry j) 0
    · exact packetLine_trace (U j) (T j) (isometry j) i
  have rank (j : h.J) (i : LineIndex (complete j) (I j)) :
      ∃ (v : (X × X) → ℂ) (c : ℂ),star c = c ∧ line j i = c • Matrix.vecMulVec v (star v) := by
    revert i
    unfold line selectedPacketLine
    cases complete j <;> intro i
    · exact packetLine_rankOne (U j) (T j) 0
    · exact packetLine_rankOne (U j) (T j) i
  let scale (j : h.J) := completeWeaveWeight (A := A j) (B := B j) (I := I j)
  have matched (j : h.J) : Channel.paired (space (U j)) (space (U j)) * lineWeave (M j) *
      Channel.paired (space (U j)) (space (U j)) = scale j • ∑ i,Channel.outer (line j i) := by
    rw [centerShape j]
    unfold line selectedPacketLine
    cases complete j with
    | false =>
      rw [selectedLine_span,cornerState,packetLine_total]
      simpa only [Bool.false_eq_true,↓reduceIte,scale,scalarWeaveWeight_eq_complete] using
        guarded_scalar_packet (U j) (T j) (isometry j)
    | true =>
      simpa [selectedLine,LineIndex,cornerState,scale] using
        guarded_complete_packet (U j) (T j) (isometry j)
  exact controls_guarded_weave_copy H h P line (fun j => space (U j)) M centerPositive centerGate
    sectorGate (fun j => (space_positive (U j)).isHermitian.eq) sectors trace rank scale
    (fun j => completeWeaveWeight_ne) matched

end Holant.Pauli.History
