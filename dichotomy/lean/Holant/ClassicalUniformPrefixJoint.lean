import Holant.ClassicalUniformPrefixControlledSpan
import Holant.ClassicalUniformPrefixConditioned
import Holant.ClassicalUniformCenterPhysical
import Holant.ClassicalUniformCenterGuardedRPR

/-! A single gate constructs the fixed-prefix KMS block-span projection
simultaneously on all branches of the joint physical history. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly History
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} (selection : N.Selection) (H : Physical S) (v : V)
  (initial : selection.LabelsAt v) (packets : History S)
  (f : ∀ v,Config (Local I B v) → ℂ)

theorem conditioned_prefix_blockSpan (available : Available (N.P v) S (f v))
    (j i : selection.Positions v) (s : Finset (selection.Positions v)) :
    let h := (selection.history H v initial).join packets
    let P := arena (N.P v)
    let grid := Slot.Array.grid (selection.grids v)
    let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate s) (grid.gate {i})
      (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
    let positive := History.positivePart h raw
    ∃ model : h.J → Option (Channel.Blocks (Config (Local I B v) × Config (Local I B v))
        (Config (Local I B v) × Config (Local I B v))),
      h.Controls (Physical.matrices (Physical.matrices P)) (fun z => branchBlockSpan (model z)) ∧
      (∀ z,Sectors (branchLine (model z))) ∧
      ∀ z,branchRho (model z) =
        (trace (prefixFiltered h positive (History.positivePart_positive h raw) z))⁻¹ •
          prefixFiltered h positive (History.positivePart_positive h raw) z := by
  let h := (selection.history H v initial).join packets
  let P := arena (N.P v)
  let grid := Slot.Array.grid (selection.grids v)
  let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate s) (grid.gate {i})
    (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
  have gate : h.Controls ((P.pair P).pair P) raw :=
    selection.conditioned_window_gate H v initial packets f available {j} s {i}
  have positiveGate := History.positivePart_gate H h ((P.pair P).pair P) raw gate
  exact History.controls_prefixBlockSpan H h P P P (History.positivePart h raw)
    (History.positivePart_positive h raw) positiveGate

theorem conditioned_prefix_uniform_center (available : Available (N.P v) S (f v))
    (j i : selection.Positions v) (s : Finset (selection.Positions v)) :
    let h := (selection.history H v initial).join packets
    let P := arena (N.P v)
    ∃ model : h.J → Option (Channel.Blocks (Config (Local I B v) × Config (Local I B v))
        (Config (Local I B v) × Config (Local I B v))),
      h.Controls (Physical.matrices (Physical.matrices P))
        (fun z => UniformCenter.center (branchBlockSpan (model z)) (powerAt_pos _ 0)) ∧
      ∀ z,Sectors (branchLine (model z)) := by
  obtain ⟨model,span,sectors,_⟩ :=
    selection.conditioned_prefix_blockSpan H v initial packets f available j i s
  refine ⟨model,?_,sectors⟩
  exact History.controls_uniform_center_on_matrix H _ _ (fun z => branchBlockSpan (model z))
    (fun z => powerAt_pos _ 0) span

theorem conditioned_prefix_blockSpanWithCopy (available : Available (N.P v) S (f v))
    (j i : selection.Positions v) (s : Finset (selection.Positions v)) :
    let h := (selection.history H v initial).join packets
    let P := arena (N.P v)
    let grid := Slot.Array.grid (selection.grids v)
    let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate s) (grid.gate {i})
      (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
    let positive := History.positivePart h raw
    ∃ model : h.J → Option (Channel.Blocks (Config (Local I B v) × Config (Local I B v))
        (Config (Local I B v) × Config (Local I B v))),
      h.Controls ((Physical.matrices P).pair (Physical.matrices P))
        (fun z => Register.control (branchLine (model z)) (branchLine (model z))) ∧
      h.Controls (Physical.matrices (Physical.matrices P)) (fun z => branchBlockSpan (model z)) ∧
      (∀ z,Sectors (branchLine (model z))) ∧
      ∀ z,branchRho (model z) =
        (trace (prefixFiltered h positive (History.positivePart_positive h raw) z))⁻¹ •
          prefixFiltered h positive (History.positivePart_positive h raw) z := by
  let h := (selection.history H v initial).join packets
  let P := arena (N.P v)
  let grid := Slot.Array.grid (selection.grids v)
  let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate s) (grid.gate {i})
    (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
  have gate : h.Controls ((P.pair P).pair P) raw :=
    selection.conditioned_window_gate H v initial packets f available {j} s {i}
  have positiveGate := History.positivePart_gate H h ((P.pair P).pair P) raw gate
  exact History.controls_prefixBlockSpanWithCopy H h P P P (History.positivePart h raw)
    (History.positivePart_positive h raw) positiveGate

end Holant.Pauli.Sites.Selection
