import Holant.ClassicalUniformPrefixSpread
import Holant.ClassicalAllSectorConditioned

/-! Every fixed prefix is available on the original common history,
including sectors where the prefix marginal is singular. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} (selection : N.Selection) (H : Physical S) (v : V)
  (initial : selection.LabelsAt v) (packets : History S)
  (f : ∀ v,Config (Local I B v) → ℂ)

omit [DecidableEq D] [Nonempty D] in
theorem conditioned_prefix_branch (a : selection.LabelsAt v)
    {j : selection.Positions v} (ready : Ready (selection.ketAt f v a))
    (window : Change.PrefixWindow ready j) :
    let grid := Slot.Array.grid (selection.grids v)
    let U := selection.localChart v a
    Slot.Spread.triple (grid.gate {j}) (grid.gate window.s) (grid.gate {window.i})
        (family (selection.E v) a) (selection.conditionedKet v f a) =
      (Fintype.card ((selection.Row v a j × Slice (selection.Row v a) window.s) × selection.Row v a window.i) : ℂ) •
        Slot.Hilbert.present
          (Slot.Hilbert.joint (Slot.chart U j) (Slot.Spread.rightView U window.s))
          (Slot.chart U window.i) window.density := by
  dsimp only
  erw [selection.conditionedKet_chart v f a]
  erw [Slot.Spread.triple_lift (Slot.Array.grid (selection.grids v))
    (family_sectors (fun i => (selection.item ⟨v,i⟩).panel.sectors)) a]
  exact Slot.Spread.Prefix.chart_transfer window (selection.localChart v a)

omit [DecidableEq D] [Nonempty D] in
theorem conditioned_prefix_branch_positive (a : selection.LabelsAt v)
    {j : selection.Positions v} (ready : Ready (selection.ketAt f v a))
    (window : Change.PrefixWindow ready j) :
    let grid := Slot.Array.grid (selection.grids v)
    (Slot.Spread.triple (grid.gate {j}) (grid.gate window.s) (grid.gate {window.i})
      (family (selection.E v) a) (selection.conditionedKet v f a)).PosSemidef := by
  dsimp only
  erw [selection.conditioned_prefix_branch v f a ready window]
  exact (Slot.Hilbert.present_pos _ _ (Change.reduced_psd (selection.ketAt f v a) window.three)).smul
    (Nat.cast_nonneg _)

theorem conditioned_prefix_normalized_branch (a : selection.LabelsAt v) (b : packets.J)
    {j : selection.Positions v} (ready : Ready (selection.ketAt f v a))
    (window : Change.PrefixWindow ready j) :
    let h := (selection.history H v initial).join packets
    let grid := Slot.Array.grid (selection.grids v)
    let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate window.s)
      (grid.gate {window.i}) (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
    let target := Slot.Hilbert.present
      (Slot.Hilbert.joint (Slot.chart (selection.localChart v a) j)
        (Slot.Spread.rightView (selection.localChart v a) window.s))
      (Slot.chart (selection.localChart v a) window.i) window.density
    (trace (History.positivePart h raw (a,b)))⁻¹ • History.positivePart h raw (a,b) =
      (trace target)⁻¹ • target := by
  let h := (selection.history H v initial).join packets
  let grid := Slot.Array.grid (selection.grids v)
  let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate window.s)
    (grid.gate {window.i}) (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
  have fixed := History.positivePart_fixed h raw (a,b)
    (selection.conditioned_prefix_branch_positive v f a ready window)
  dsimp only
  erw [fixed]
  unfold raw
  dsimp only
  erw [selection.conditioned_prefix_branch v f a ready window]
  apply Pauli.trace_normalize_smul
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

/-- At the selected branch, the same common triple gate supplies the
actual fixed-prefix density in its physical chart. -/
theorem conditioned_prefix_has (available : Available (N.P v) S (f v))
    {j : selection.Positions v} (ready : Ready (selection.ketAt f v initial))
    (window : Change.PrefixWindow ready j) :
    let h := (selection.history H v initial).join packets
    let P := arena (N.P v)
    let U := selection.localChart v initial
    h.Has ((P.pair P).pair P)
      (Slot.Hilbert.present
        (Slot.Hilbert.joint (Slot.chart U j) (Slot.Spread.rightView U window.s))
        (Slot.chart U window.i) window.density) := by
  let h := (selection.history H v initial).join packets
  let P := arena (N.P v)
  let grid := Slot.Array.grid (selection.grids v)
  let U := selection.localChart v initial
  let c : ℂ := Fintype.card ((selection.Row v initial j × Slice (selection.Row v initial) window.s) × selection.Row v initial window.i)
  have live : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have gate : h.Has ((P.pair P).pair P)
      (c • Slot.Hilbert.present
        (Slot.Hilbert.joint (Slot.chart U j) (Slot.Spread.rightView U window.s))
        (Slot.chart U window.i) window.density) := by
    refine ⟨fun z => Slot.Spread.triple (grid.gate {j}) (grid.gate window.s) (grid.gate {window.i})
      (family (selection.E v) z.1) (selection.conditionedKet v f z.1),
      selection.conditioned_window_gate H v initial packets f available {j} window.s {window.i},?_⟩
    exact selection.conditioned_prefix_branch v f initial ready window
  have normalized := gate.smul c⁻¹
  rw [smul_smul,inv_mul_cancel₀ live,one_smul] at normalized
  exact normalized

end Holant.Pauli.Sites.Selection
