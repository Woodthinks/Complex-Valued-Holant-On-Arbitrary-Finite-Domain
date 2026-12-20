import Holant.ClassicalUniformCenterPacketCorner
import Holant.ClassicalUniformCenterPrefix

/-! The fixed prefix fold can use a different actual physical packet,
dimension and spectator on each history branch. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel Cook.Directed Slot.Hilbert History
open scoped Classical

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {base : Bundle C} {S : Set (Gate base D)} (physical : Physical S) (h : History S)
  (P : Placement C D X)
  {A B G : h.J → Type}
  [∀ j,Fintype (A j)] [∀ j,DecidableEq (A j)] [∀ j,Nonempty (A j)]
  [∀ j,Fintype (B j)] [∀ j,DecidableEq (B j)] [∀ j,Nonempty (B j)]
  [∀ j,Fintype (G j)] [∀ j,AddCommGroup (G j)]
  (U : ∀ j,Matrix X (A j × B j) ℂ) (T : ∀ j,Projective (A j) (G j))

def packetScalar (j : h.J) : Op (HH (X := X)) :=
  cornerState (packetLine (U j) (T j)) (Fintype.card (G j) : ℂ)⁻¹ false

def packetComplete (j : h.J) : Op (HH (X := X)) :=
  cornerState (packetLine (U j) (T j)) (Fintype.card (G j) : ℂ)⁻¹ true

include physical in
theorem controls_packet_prefix (isometry : ∀ j,(U j)ᴴ * U j = 1)
    (initial : h.J → Bool) (stages : List (h.J → Bool))
    (start : h.Controls (Physical.matrices (Physical.matrices P))
      (branchChoice h (packetScalar h U T) (packetComplete h U T) initial))
    (available : ∀ flag ∈ stages,h.Controls (Physical.matrices (Physical.matrices P))
      (branchChoice h (packetScalar h U T) (packetComplete h U T) flag)) :
    h.Controls (Physical.matrices (Physical.matrices P))
      (branchChoice h (packetScalar h U T) (packetComplete h U T) (prefixFlag h initial stages)) := by
  apply controls_prefix_branchChoices h physical P (packetScalar h U T) (packetComplete h U T) ?_
    initial stages start available
  intro j a b
  simpa [packetScalar,packetComplete,cornerState] using packet_center_product (U j) (T j) (isometry j) a b

end Holant.Pauli.UniformCenter
