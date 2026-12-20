import Holant.ClassicalUniformPrefixScaled
import Holant.ClassicalUniformPrefixSaturatedModel
import Holant.ClassicalUniformPrefixConditioned
import Holant.ClassicalUniformPrefixControlledSpan

/-! The dependent and trivial branches of the common prefix test. -/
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

set_option maxHeartbeats 560000 in
theorem prefix_already_full_shape (a : selection.LabelsAt v) (b : packets.J)
    {j : selection.Positions v} {κ : ℂ} (ready : Ready (κ • selection.ketAt f v a))
    (window : Change.PrefixWindow ready j)
    (old : ready.ranks.dependent j window.s)
    (model : ((selection.history H v initial).join packets).J →
      Option (Blocks (Config (Local I B v) × Config (Local I B v))
        (Config (Local I B v) × Config (Local I B v))))
    (rho : let h := (selection.history H v initial).join packets
      let grid := Slot.Array.grid (selection.grids v)
      let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate window.s)
        (grid.gate {window.i}) (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
      ∀ z,branchRho (model z) =
        (trace (prefixFiltered h (History.positivePart h raw) (History.positivePart_positive h raw) z))⁻¹ •
          prefixFiltered h (History.positivePart h raw) (History.positivePart_positive h raw) z) :
    let Uj := Slot.chart (selection.localChart v a) j
    branchBlockSpan (model (a,b)) = scalarSlotCenter Uj := by
  let h := (selection.history H v initial).join packets
  let grid := Slot.Array.grid (selection.grids v)
  let U := selection.localChart v a
  let Uj := Slot.chart U j
  let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate window.s)
    (grid.gate {window.i}) (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
  let Ui := Slot.chart U window.i
  let Vprefix := Slot.Spread.rightView U window.s
  obtain ⟨c,hc,rawEq⟩ := selection.conditioned_scaled_branch v f a ready window
  have rawPositive := (present_pos
    (joint Uj Vprefix) Ui (Change.reduced_psd (κ • selection.ketAt f v a) window.three)).smul
      (by exact_mod_cast hc.le : (0 : ℂ) ≤ c)
  have chartIso : Uᴴ * U = 1 := grid.iso a
  have ujIso : Ujᴴ * Uj = 1 := Slot.chart_iso chartIso j
  have uiIso : Uiᴴ * Ui = 1 := Slot.chart_iso chartIso window.i
  have prefixIso : Vprefixᴴ * Vprefix = 1 := Slot.Spread.right_iso chartIso window.s
  have source : History.positivePart h raw (a,b) =
      (c : ℂ) • present (joint Uj Vprefix) Ui window.density := by
    have fixed := History.positivePart_fixed h raw (a,b) (by
      unfold raw
      dsimp only
      erw [rawEq]
      exact rawPositive)
    rw [fixed]
    unfold raw
    dsimp only
    erw [rawEq]
  have sat : (right (left window.density)).rank =
      Fintype.card (selection.Row v a j) * (left window.density).rank := by
    rw [window.prefix_marginal,window.density_left,
      reduced_rank _ window.old (Bundle.view (selection.Row v a) (insert j window.s))]
    exact old
  exact saturated_model Uj Vprefix Ui ujIso prefixIso uiIso window.density
    (reduced_psd _ window.three) (reduced_trace _ window.three ready.normalized) sat hc
    (History.positivePart_positive h raw (a,b)) source (model (a,b)) (rho (a,b))

end Holant.Pauli.Sites.Selection
