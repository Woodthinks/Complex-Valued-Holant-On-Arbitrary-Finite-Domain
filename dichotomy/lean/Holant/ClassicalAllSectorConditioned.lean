import Holant.ClassicalAllSectorPacketPoints
import Holant.ClassicalProbeModels
import Holant.ClassicalControlledTriple
import Holant.ClassicalControlledGram
import Holant.ClassicalAllSectorIdentity
import Holant.ClassicalSectorPowerScaling

/-! One history-controlled ket gate contains all vertex block branches.
The packet history can be added without changing any branch. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} (W : N.Selection) (H : Physical S) (v : V)
  (initial : W.LabelsAt v) (packets : History S)
  (f : ∀ v,Config (Local I B v) → ℂ)

def conditionedKet (a : W.LabelsAt v) : Op (Config (Local I B v)) :=
  vecMulVec (Conditional.project (W.E v) (f v) a) (star (Conditional.project (W.E v) (f v) a))

theorem conditionedKet_gate (available : Available (N.P v) S (f v)) :
    let h := (W.history H v initial).join packets
    (h.P.pair (arena (N.P v))).Allows S
      (Register.control h.E (fun j => W.conditionedKet v f j.1)) := by
  have gate := Conditional.conditioned H
    (fun i => (W.item ⟨v,i⟩).panel.sectors)
    (fun i => (W.item ⟨v,i⟩).panel.gate) available
  exact Display.keep_left H packets.code gate

/-- The same history also supplies the identity line of its current
physical block, including branches without a registered packet. -/
theorem conditioned_identity_gate (i : I v) :
    let h := (W.history H v initial).join packets
    let Q := Physical.matrices (N.P v i)
    (h.P.pair (Q.pair Q)).Allows S (Register.control h.E (fun j =>
      Register.control (fun _ : Unit => Display.Code.matrixIdentity (E := W.E v i) (j.1 i))
        (fun _ : Unit => Display.Code.matrixIdentity (E := W.E v i) (j.1 i)))) := by
  let first := W.history H v initial
  let h := first.join packets
  let block : Display.Code S (N.P v i) (W.E v i) :=
    ⟨(W.item ⟨v,i⟩).panel.sectors,(W.item ⟨v,i⟩).panel.gate⟩
  have read : Display.Reads S h.P h.E (N.P v i) (W.E v i) (fun j => j.1 i) :=
    History.join_preserves_read H first packets (fun labels => labels i)
      (W.history_reads_block H v initial i)
  exact Display.controlled_matrixIdentity H h.code block (fun j => j.1 i) read

omit [DecidableEq D] [Nonempty D] [(p : (v : V) × I v) → DecidableEq (B p)] in
theorem conditionedKet_chart (a : W.LabelsAt v) :
    W.conditionedKet v f a = expand (W.localChart v a)
      (vecMulVec (W.ketAt f v a) (star (W.ketAt f v a))) := by
  have restore := Slot.Array.restore (W.grids v) (f v) a
  rw [conditionedKet,Channel.expand,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec,restore]

/-- For each fixed set of three windows, all block labels are processed
by the same physical gate on the same joint packet history. -/
theorem conditioned_window_gate (available : Available (N.P v) S (f v))
    (r s t : Finset (W.Positions v)) :
    let h := (W.history H v initial).join packets
    let P := arena (N.P v)
    let grid := Slot.Array.grid (W.grids v)
    h.Controls ((P.pair P).pair P) (fun j =>
      Slot.Spread.triple (grid.gate r) (grid.gate s) (grid.gate t)
        ((family (W.E v)) j.1) (W.conditionedKet v f j.1)) := by
  let first := W.history H v initial
  let h := first.join packets
  let P := arena (N.P v)
  let grid := Slot.Array.grid (W.grids v)
  have exchange (u : Finset (W.Positions v)) : h.Controls (P.pair P) (fun _ => grid.gate u) :=
    History.controls_constant H h (P.pair P)
      (Slot.Array.available (W.grids v) H (fun i => (W.item ⟨v,i⟩).gates) u)
  have block : h.Controls P (fun j => family (W.E v) j.1) :=
    History.join_reads_left H first packets
  have ket : h.Controls P (fun j => W.conditionedKet v f j.1) :=
    W.conditionedKet_gate H v initial packets f available
  exact History.controls_triple H h P (exchange r) (exchange s) (exchange t) block ket

omit [DecidableEq D] [Nonempty D] in
/-- At a branch where the chosen window is valid, the common gate has
exactly the density used by the registration theorem. -/
theorem conditioned_window_branch (a : W.LabelsAt v)
    {j : W.Positions v} (ready : Ready (W.ketAt f v a)) (window : Window ready j) :
    let grid := Slot.Array.grid (W.grids v)
    let U := W.localChart v a
    Slot.Spread.triple (grid.gate {j}) (grid.gate window.s) (grid.gate {window.i})
        (family (W.E v) a) (W.conditionedKet v f a) =
      (Fintype.card ((W.Row v a j × Slice (W.Row v a) window.s) × W.Row v a window.i) : ℂ) •
        Slot.Hilbert.present
          (Slot.Hilbert.joint (Slot.chart U j) (Slot.Spread.rightView U window.s))
          (Slot.chart U window.i) window.density := by
  dsimp only
  erw [W.conditionedKet_chart v f a]
  erw [Slot.Spread.triple_lift (Slot.Array.grid (W.grids v))
    (family_sectors (fun i => (W.item ⟨v,i⟩).panel.sectors)) a]
  exact Slot.Spread.chart_transfer window (W.localChart v a)

omit [DecidableEq D] [Nonempty D] in
theorem conditioned_window_branch_positive (a : W.LabelsAt v)
    {j : W.Positions v} (ready : Ready (W.ketAt f v a)) (window : Window ready j) :
    let grid := Slot.Array.grid (W.grids v)
    (Slot.Spread.triple (grid.gate {j}) (grid.gate window.s) (grid.gate {window.i})
      (family (W.E v) a) (W.conditionedKet v f a)).PosSemidef := by
  dsimp only
  erw [W.conditioned_window_branch v f a ready window]
  exact (Slot.Hilbert.present_pos _ _ (Change.reduced_psd (W.ketAt f v a) window.three)).smul
    (Nat.cast_nonneg _)

theorem conditioned_window_positivePart_branch (a : W.LabelsAt v)
    {j : W.Positions v} (ready : Ready (W.ketAt f v a)) (window : Window ready j) :
    let h := (W.history H v initial).join packets
    let grid := Slot.Array.grid (W.grids v)
    let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate window.s)
      (grid.gate {window.i}) (family (W.E v) z.1) (W.conditionedKet v f z.1)
    History.positivePart h raw (a,packets.val) = raw (a,packets.val) := by
  exact History.positivePart_fixed _ _ _ (W.conditioned_window_branch_positive v f a ready window)

/-- The normalized common branch is exactly the normalized window
density used in the original registration argument. -/
theorem conditioned_window_normalized_branch (a : W.LabelsAt v)
    {j : W.Positions v} (ready : Ready (W.ketAt f v a)) (window : Window ready j) :
    let h := (W.history H v initial).join packets
    let grid := Slot.Array.grid (W.grids v)
    let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate window.s)
      (grid.gate {window.i}) (family (W.E v) z.1) (W.conditionedKet v f z.1)
    let target := Slot.Hilbert.present
      (Slot.Hilbert.joint (Slot.chart (W.localChart v a) j)
        (Slot.Spread.rightView (W.localChart v a) window.s))
      (Slot.chart (W.localChart v a) window.i) window.density
    (Matrix.trace (History.positivePart h raw (a,packets.val)))⁻¹ •
        History.positivePart h raw (a,packets.val) = (Matrix.trace target)⁻¹ • target := by
  dsimp only
  erw [W.conditioned_window_positivePart_branch H v initial packets f a ready window]
  dsimp only
  erw [W.conditioned_window_branch v f a ready window]
  apply Pauli.trace_normalize_smul
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

/-- A single supported filtered Gram is available for every fixed
window, on every branch of the joint packet history. -/
theorem conditioned_window_filter_gate (available : Available (N.P v) S (f v))
    (r s t : Finset (W.Positions v)) :
    let h := (W.history H v initial).join packets
    let P := arena (N.P v)
    let grid := Slot.Array.grid (W.grids v)
    let raw := fun j : h.J => Slot.Spread.triple (grid.gate r) (grid.gate s) (grid.gate t)
      (family (W.E v) j.1) (W.conditionedKet v f j.1)
    let positive := History.positivePart h raw
    let inverse := fun j => powerAt (Channel.left_pos (History.positivePart_positive h raw j)) (-(1/2))
    h.Controls (Pauli.Physical.matrices (P.pair P)) (fun j =>
      powerAt (History.positivity (positive j) (inverse j)) 0) := by
  let h := (W.history H v initial).join packets
  let P := arena (N.P v)
  let grid := Slot.Array.grid (W.grids v)
  let raw := fun j : h.J => Slot.Spread.triple (grid.gate r) (grid.gate s) (grid.gate t)
    (family (W.E v) j.1) (W.conditionedKet v f j.1)
  have gate : h.Controls ((P.pair P).pair P) raw :=
    W.conditioned_window_gate H v initial packets f available r s t
  have part := History.positivePart_gate H h ((P.pair P).pair P) raw gate
  exact History.controls_normalized_filter H h (P.pair P) P (History.positivePart h raw)
    (History.positivePart_positive h raw) part

end Holant.Pauli.Sites.Selection
