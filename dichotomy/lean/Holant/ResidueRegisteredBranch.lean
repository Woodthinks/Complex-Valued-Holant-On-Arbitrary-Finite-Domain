import Holant.ResidueRegisteredMask
import Holant.ResidueRegisteredObservationCopy
import Holant.ClassicalTerminalPacketHistory

/-! Physicality of every complete branch in the original slot. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Profile
open Matrix Channel Cook.Directed Conditional Slot Slot.Hilbert UniformCenter History
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} (W : N.Profile p) (i : W.L.I)

variable [DecidableEq D] [Nonempty D] [∀ q,DecidableEq (B q)] (H : Physical S)
  (h : History S) (tag : h.J → W.J) (live full : h.J → Prop)
  (M : h.J → Op ((B p × B p) × (B p × B p)))

include H in
theorem branch_packet
    (read : Display.Reads S h.P h.E (N.position p) W.E tag)
    (gate : h.Controls (Physical.matrices (Physical.matrices (N.position p))) M)
    (pos : ∀ z,(M z).PosSemidef)
    (shape : ∀ z,CenterAt (W.L.position i (tag z)) (live z) (full z) (M z))
    (z : h.J) (l : live z) (f : full z) :
    ∃ T : W.Packet (tag z) i, M z = W.diagonal i (tag z) T := by
  let code : Display.Code S (N.position p) W.E := ⟨W.panel.sectors,W.panel.gate⟩
  have sector := read.control H code (W.L.matrixSector_control H code i (W.gates {i}))
  obtain ⟨n,g,T,eq,copy⟩ := copies_of_center H h (N.position p)
    (fun t => W.L.position i (tag t)) live full M
    (fun t => W.L.position_iso i (tag t)) pos gate sector shape z l f
  let _ := g
  have size : n = Fintype.card (W.L.T (tag z) i) ^ 2 := by
    simpa using T.cardinality
  exact ⟨⟨n,T,size,copy⟩,eq⟩

omit [DecidableEq D] [Nonempty D] [∀ q,DecidableEq (B q)] in
theorem diagonal_idempotent (j : W.J) (T : W.Packet j i) :
    W.diagonal i j T * W.diagonal i j T = W.diagonal i j T :=
  (packetLine_sectors (W.L.position i j) T.T (W.L.position_iso i j)).outer_span_idempotent
    (packetLine_trace _ T.T (W.L.position_iso i j))

end Holant.Pauli.Sites.Profile
