import Holant.ClassicalUniformPrefixFold
import Holant.ClassicalUniformPrefixPortControl
import Holant.ClassicalUniformPrefixPortAction

/-! The uniform prefix center on a single physical port of a vertex,
with inactive, scalar and packet labels sharing the same gate. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly History Slot.Hilbert
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} (selection : N.Selection) (H : Physical S) (v : V)
  (initial : selection.LabelsAt v) (packets : History S)
  (f : ∀ v,Config (Local I B v) → ℂ)


set_option maxHeartbeats 1300000 in
theorem conditioned_slot_center (available : Available (N.P v) S (f v))
    (complete : selection.CompleteAt f) (j : selection.Positions v) :
    let h := (selection.history H v initial).join packets
    let Q := N.P v j.1
    let X := B ⟨v,j.1⟩
    ∃ M : h.J → Op ((X × X) × (X × X)),
      (∀ z,(M z).PosSemidef) ∧ h.Controls (Physical.matrices (Physical.matrices Q)) M ∧
      ∀ (a : selection.LabelsAt v) (b : packets.J),
        (selection.ketAt f v a = 0 → M (a,b) = 0) ∧
        ∀ (κ : ℂ) (ready : Ready (κ • selection.ketAt f v a)),
          PrefixValue ((selection.item ⟨v,j.1⟩).L.position j.2 (a j.1))
            (ready.unpairedSlot j) (M (a,b)) := by
  let h := (selection.history H v initial).join packets
  obtain ⟨M,positive,gate,shape⟩ :=
    selection.conditioned_prefix_center H v initial packets f available complete j
  let e := (Slot.Array.portSplit (Local I B v) j.1).symm
  have order : Placement.Order ((N.P v j.1).pair (Assembly.space (N.P v) {j.1}ᶜ))
      (arena (N.P v)) e :=
    ((Assembly.single (N.P v) j.1).split_order (Assembly.view (N.P v) {j.1}ᶜ)).inverse
  refine ⟨fun z => portSupport e (positive z),fun z => powerAt_pos _ _,
    controls_portSupport H h order positive gate,?_⟩
  intro a b
  refine ⟨fun dead => portSupport_dead e (positive (a,b)) ((shape a b).1 dead),?_⟩
  intro κ ready
  let U := Slot.chart (selection.localChart v a) j
  let W := (selection.item ⟨v,j.1⟩).L.position j.2 (a j.1)
  have iso : Uᴴ * U = 1 := Slot.chart_iso ((Slot.Array.grid (selection.grids v)).iso a) j
  have actual : Wᴴ * W = 1 := (selection.item ⟨v,j.1⟩).L.position_iso j.2 (a j.1)
  exact portSupport_value e U W _ (Slot.Array.port_action (selection.grids v) a j.1 j.2)
    iso actual (positive (a,b)) ((shape a b).2 κ ready)

end Holant.Pauli.Sites.Selection
