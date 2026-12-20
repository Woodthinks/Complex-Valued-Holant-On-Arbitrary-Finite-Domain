import Holant.ResidueTerminalPortColumns
import Holant.ResidueTerminalRawProductGauge

/-! Actual playback at either incidence has the mask raw slot and
the very same local rowFrame gauge. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
  Oracle.Chart.JointFrame Oracle.Chart.Weyl
open Channel.Filtration.ReplayOp Channel.Filtration.Controlled
open Pauli.Sites.Selection
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Physical.Input k D I} {n : NormalModel pin b M L E y}
  (P : n.Playback)

/-- Exact raw slot columns in the playback chart, including the
physical unitary factor of the selected slot. -/
theorem actual_port_raw_slot (q : Σ w,I w) (j : n.scan.Selection.J q)
    (i : (n.scan.Selection.item q).L.I) :
    let grid := (n.scan.Selection.item q).L
    let U := inc ℂ (PartialGrid.slot (n.placement.viewed.loc q) j)
    let X := fun t => (n.placement.slots q j t).val
    stack (P.src q).g.val ((P.src q).g.val)ᴴ * Slot.Hilbert.raw (Slot.chart (grid.V j) i) =
      (stack U Uᴴ * slotEmbedding (A := grid.T j) i) * stack (X i) (X i)ᴴ := by
  let grid := (n.scan.Selection.item q).L
  let U := inc ℂ (PartialGrid.slot (n.placement.viewed.loc q) j)
  let X := fun t => (n.placement.slots q j t).val
  have unitary (t : grid.I) : X t * (X t)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (n.placement.slots q j t).property
  have columns : (P.src q).g.val * grid.V j = P.portSectorPhase q j • (U * kron X) := by
    exact P.actual_port_sector_columns q j
  change stack (P.src q).g.val ((P.src q).g.val)ᴴ * Slot.Hilbert.raw (Slot.chart (grid.V j) i) = _
  exact Slot.Hilbert.raw_chart_playback_gauge (P.src q).g.val (grid.V j) U X unitary
    (P.portSectorPhase q j) (P.portSectorPhase_unit q j) columns i

/-- The reciprocal raw slot has the corresponding normalized mask
readback and the inverse local rowFrame. -/
theorem actual_port_raw_slot_back (q : Σ w,I w) (j : n.scan.Selection.J q)
    (i : (n.scan.Selection.item q).L.I) :
    let grid := (n.scan.Selection.item q).L
    let U := inc ℂ (PartialGrid.slot (n.placement.viewed.loc q) j)
    let X := fun t => (n.placement.slots q j t).val
    ((Fintype.card (Slot.rest (grid.T j) i) : ℂ)⁻¹ • (Slot.Hilbert.raw (Slot.chart (grid.V j) i))ᴴ) *
      stack ((P.src q).g.val)ᴴ (P.src q).g.val =
      stack (X i)ᴴ (X i) * (slotReadback (A := grid.T j) i * stack Uᴴ U) := by
  let grid := (n.scan.Selection.item q).L
  let U := inc ℂ (PartialGrid.slot (n.placement.viewed.loc q) j)
  let X := fun t => (n.placement.slots q j t).val
  have rest : Fintype.card (Slot.rest (grid.T j) i) = Fintype.card (Rest (grid.T j) i) := by
    apply Fintype.card_congr
    exact Equiv.piCongrLeft (fun t : {t // t ≠ i} => (grid.T j) t.val)
      (Equiv.subtypeEquivRight fun t => by simp)
  have stackAdj {A B : Type} [Fintype A] [Fintype B]
      (V : Matrix A B ℂ) (W : Matrix B A ℂ) : (stack V W)ᴴ = stack Vᴴ Wᴴ := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [stack,Matrix.transpose_apply,Matrix.conjTranspose_apply]
  have embAdj : (slotEmbedding (A := grid.T j) (K := ℂ) i)ᴴ =
      (slotEmbedding (A := grid.T j) (K := ℂ) i)ᵀ := by
    ext ⟨a,b⟩ ⟨x,y⟩
    simp [slotEmbedding,binaryEmbedding,Matrix.conjTranspose_apply,Matrix.transpose_apply]
  have h := congrArg Matrix.conjTranspose (P.actual_port_raw_slot q j i)
  simp only [Matrix.conjTranspose_mul,stackAdj,Matrix.conjTranspose_conjTranspose,embAdj] at h
  change (Fintype.card (Slot.rest (grid.T j) i) : ℂ)⁻¹ • _ * _ = _
  rw [Matrix.smul_mul,h,rest]
  simp only [slotReadback,Matrix.mul_smul,Matrix.smul_mul]
  rfl

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
