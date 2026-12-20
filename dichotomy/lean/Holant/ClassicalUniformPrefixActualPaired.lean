import Holant.ClassicalUniformPrefixActualBlocks
import Holant.ClassicalUniformPrefixSingletonShape
import Holant.ClassicalUniformPrefixPureBlocks

/-! Physical full-sector shape at a first change with the pure partner. -/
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

theorem prefix_paired_full_shape (a : selection.LabelsAt v) (b : packets.J)
    {j : selection.Positions v} {κ : ℂ} (ready : Ready (κ • selection.ketAt f v a))
    (window : Change.PrefixWindow ready j) (K : Change.PrefixSupport ready window.s)
    (nontrivial : 1 < ready.ranks.dim j)
    (old : ready.ranks.independent j window.s)
    (dependent : ready.ranks.dependent j (insert window.i window.s))
    (paired : ¬ ready.ranks.independent j {window.i})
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
  let W := prefixFiltered h (History.positivePart h raw) (History.positivePart_positive h raw) (a,b)
  obtain ⟨M,e,rhoM,lines⟩ := selection.prefix_model_actual_blocks H v initial packets f
    a b ready window K nontrivial old model rho
  have cLive : (trace W)⁻¹ ≠ 0 := by
    intro zero
    rw [zero,zero_smul] at rhoM
    have tr := M.rho_trace
    rw [rhoM,Matrix.trace_zero] at tr
    exact zero_ne_one tr
  have blocks := window.middle_paired_blocks K nontrivial old dependent paired M cLive rhoM
  have iso : Ujᴴ * Uj = 1 := Slot.chart_iso (grid.iso a) j
  have inhabited : Nonempty (Fin (branchCount (model (a,b)))) := by
    obtain ⟨i⟩ := amplitude_nonempty M.p
    exact ⟨e i⟩
  apply branch_full_input Uj (model (a,b)) iso inhabited
  intro i
  rw [← e.apply_symm_apply i,← lines,blocks,Channel.expand,Matrix.mul_one]
  rfl

end Holant.Pauli.Sites.Selection
