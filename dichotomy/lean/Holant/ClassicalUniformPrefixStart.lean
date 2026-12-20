import Holant.ClassicalUniformPrefixSectorGate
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


omit [DecidableEq D] [Nonempty D] [(p : (v : V) × I v) → DecidableEq (B p)] in
theorem conditioned_trace_zero (a : selection.LabelsAt v) :
    trace (selection.conditionedKet v f a) = 0 ↔ selection.ketAt f v a = 0 := by
  have iso : (selection.localChart v a)ᴴ * selection.localChart v a = 1 :=
    (Slot.Array.grid (selection.grids v)).iso a
  rw [selection.conditionedKet_chart v f a,expand_trace iso,
    Matrix.trace_vecMulVec,dotProduct_comm,dotProduct_star_self_eq_zero]

theorem conditioned_empty_center (available : Available (N.P v) S (f v))
    (j : selection.Positions v) :
    let h := (selection.history H v initial).join packets
    let P := arena (N.P v)
    h.Controls (Physical.matrices (Physical.matrices P)) (fun z =>
      if selection.ketAt f v z.1 = 0 then 0 else scalarSlotCenter (Slot.chart (selection.localChart v z.1) j)) := by
  let h := (selection.history H v initial).join packets
  let P := arena (N.P v)
  have ket : h.Controls P (fun z => selection.conditionedKet v f z.1) :=
    selection.conditionedKet_gate H v initial packets f available
  have spaceGate : h.Controls (Physical.matrices P)
      (fun z => space (Slot.chart (selection.localChart v z.1) j)) :=
    selection.conditioned_slot_space H v initial packets j
  have gate := controls_masked_line H h spaceGate ket
  have line (a : selection.LabelsAt v) :
      Route.line (pack (space (Slot.chart (selection.localChart v a) j))) =
        scalarSlotCenter (Slot.chart (selection.localChart v a) j) :=
    line_space_scalar _ (Slot.chart_iso ((Slot.Array.grid (selection.grids v)).iso a) j)
  have same : (fun z : h.J => if trace (selection.conditionedKet v f z.1) = 0 then 0
      else Route.line (pack (space (Slot.chart (selection.localChart v z.1) j)))) =
      (fun z => if selection.ketAt f v z.1 = 0 then 0
      else scalarSlotCenter (Slot.chart (selection.localChart v z.1) j)) := by
    funext z
    obtain ⟨a,b⟩ := z
    exact if_congr (selection.conditioned_trace_zero v f a) rfl (line a)
  exact (congrArg (h.Controls (Physical.matrices (Physical.matrices P))) same).mp gate

end Holant.Pauli.Sites.Selection
