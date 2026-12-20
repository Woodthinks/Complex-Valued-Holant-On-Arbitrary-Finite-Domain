import Holant.ClassicalUniformPrefixOuter
import Holant.ClassicalUniformPrefixConditioned
import Holant.ClassicalRouteAnchor

/-! A common control for the slot space and the empty prefix. -/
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


set_option maxHeartbeats 1400000 in
theorem conditioned_slot_space (j : selection.Positions v) :
    let h := (selection.history H v initial).join packets
    let P := arena (N.P v)
    h.Controls (Physical.matrices P) (fun z => space (Slot.chart (selection.localChart v z.1) j)) := by
  let grid := Slot.Array.grid (selection.grids v)
  let P := arena (N.P v)
  let block : Display.Code S P (family (selection.E v)) :=
    (selection.history H v initial).code
  have raw : (P.pair P).Allows S (grid.gate {j}) :=
    Slot.Array.available (selection.grids v) H (fun i => (selection.item ⟨v,i⟩).gates) {j}
  have gate := grid.matrixSector_control H block j raw
  have joint := Display.keep_left H packets.code gate
  exact joint


end Holant.Pauli.Sites.Selection
