import Holant.ResidueRegisteredCoherence
import Holant.ResidueRegisteredContainment
import Holant.ClassicalUniformCenterScalarFold
import Holant.ClassicalUniformCenterOuter
import Holant.ResidueRegisteredFiber

/-! A slot measurement on a physical sector register. Changing the
representatives of a Pauli packet preserves the measurement. -/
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

def blockHistory [∀ q, DecidableEq (B q)] (j : W.J) : History S where
  A := B p
  J := W.J
  P := N.position p
  E := W.E
  code := ⟨W.panel.sectors,W.panel.gate⟩
  val := j

def diagonal (j : W.J) (T : W.Packet j i) :=
  ∑ s,Channel.outer (packetLine (W.L.position i j) T.T s)

def mask (f : W.J → Prop) (m : ∀ j,f j → W.Marked j i) (j : W.J) :=
  if u : f j then W.diagonal i j (W.recover j i (m j u))
  else scalarSlotCenter (W.L.position i j)

def Realizes (f : W.J → Prop) : Prop :=
  ∃ m : ∀ j,f j → W.Marked j i,
    ((N.position p).pair (Physical.matrices (Physical.matrices (N.position p)))).Allows S
      (Register.control W.E (W.mask i f m))

theorem mask_false {f : W.J → Prop} (m : ∀ j,f j → W.Marked j i) {j : W.J} (hf : ¬f j) :
    W.mask i f m j = scalarSlotCenter (W.L.position i j) := dite_eq_right hf

variable [DecidableEq D] [Nonempty D] [∀ q,DecidableEq (B q)] (H : Physical S)

include H in
theorem diagonal_unique (j : W.J) (T R : W.Packet j i) :
    W.diagonal i j T = W.diagonal i j R := by
  obtain ⟨h,u⟩ := T.physical
  obtain ⟨k,v⟩ := R.physical
  exact packet_center_eq_of_histories (W.L.position i j) T.T R.T H
    (W.L.position_iso i j) u v

include H in
theorem mask_true {f : W.J → Prop} (m : ∀ j,f j → W.Marked j i) {j : W.J}
    (hf : f j) (T : W.Packet j i) : W.mask i f m j = W.diagonal i j T := by
  rw [mask,dite_eq_left hf]
  exact W.diagonal_unique i H j _ T

omit [DecidableEq D] [Nonempty D] [(q : (v : V) × I v) → DecidableEq (B q)] in
theorem mask_positive {f : W.J → Prop} (m : ∀ j,f j → W.Marked j i) (j : W.J) :
    (W.mask i f m j).PosSemidef := by
  unfold mask
  split
  · rename_i hj
    let T := W.recover j i (m j hj)
    exact Sectors.outer_span_positive (packetLine_sectors (W.L.position i j) T.T (W.L.position_iso i j))
      (packetLine_trace _ T.T (W.L.position_iso i j))
  · exact scalarSlotCenter_positive _

end Holant.Pauli.Sites.Profile
