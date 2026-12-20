import Holant.ResidueTerminalMaskColumns
import Holant.ResidueTerminalMaskSlotSpace
import Holant.MachineTerminalFramedGrid

/-! In the actual playback source chart, every numbered sector slot is
the canonical slot projector in the same plan.loc mask frame. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
open Channel.Filtration.ReplayOp Channel.Filtration.Controlled
open Pauli.Sites.Selection Oracle.Chart.JointFrame Oracle.Chart.Weyl
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Physical.Input k D I} {n : NormalModel pin b M L E y}
  (P : n.Playback)

/-- The source slot's projector has a rational mask-coordinate
presentation, independent of the physical product rotations. -/
theorem source_slot_mask (c : C) (j : n.scan.Selection.J (headAt pin c))
    (i : (n.scan.Selection.item (headAt pin c)).L.I) :
    let p := headAt pin c
    let grid := (n.scan.Selection.item p).L
    let U := inc ℂ (PartialGrid.slot (n.placement.plan.loc c) j)
    Controlled.conj ((P.src p).pair (P.src p).dual).g (grid.matrixSector i j) =
      stack U Uᴴ * canonicalSlot (A:=grid.T j) (K:=ℂ) i * stack Uᴴ U := by
  let p := headAt pin c
  let grid := (n.scan.Selection.item p).L
  let F := n.placement.slots p
  let U := inc ℂ (PartialGrid.slot (n.placement.plan.loc c) j)
  let source := P.src p
  let changed := grid.inChart source (by rfl)
  have chart : Controlled.conj (source.pair source.dual).g (grid.matrixSector i j) =
      Slot.Hilbert.space (Slot.chart (source.g.val * grid.V j) i) := by
    rw [← grid.inChart_matrixSector source (by rfl)
      (n.scan.Selection.item p).panel.sectors i j]
    rfl
  obtain ⟨phaseCoeff,hphaseCoeff,column⟩ := P.source_sector_columns c j
  let X (t : grid.I) := (F j t).val
  let Z (t : grid.I) := (X t)ᴴ
  have xz (t : grid.I) : X t * Z t = 1 := by
    exact Matrix.mem_unitaryGroup_iff.mp (F j t).property
  have zx (t : grid.I) : Z t * X t = 1 := by
    exact Matrix.mem_unitaryGroup_iff'.mp (F j t).property
  have units (t : grid.I) : (Fintype.card (Rest (grid.T j) t) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have inverse : (Sites.Profile.gate F j)ᴴ = kron Z := by
    simp only [Sites.Profile.gate,Change.kron_star]
    rfl
  have phaseCoeffpair : phaseCoeff * star phaseCoeff = 1 := by simpa [mul_comm] using hphaseCoeff
  have stackPhase (A : Matrix D (Word (grid.T j)) ℂ) :
      stack (phaseCoeff • A) ((phaseCoeff • A)ᴴ) = stack A Aᴴ := by
    ext ⟨a,b⟩ ⟨x,y⟩
    simp only [stack,Matrix.kronecker_apply,Matrix.transpose_apply,
      Matrix.conjTranspose_smul,Matrix.smul_apply,smul_eq_mul]
    rw [show (phaseCoeff * A a x) * (star phaseCoeff * Aᴴ y b) =
      (phaseCoeff * star phaseCoeff) * (A a x * Aᴴ y b) by ring,phaseCoeffpair,one_mul]
  have reversePhase (A : Matrix D (Word (grid.T j)) ℂ) :
      stack ((phaseCoeff • A)ᴴ) (phaseCoeff • A) = stack Aᴴ A := by
    ext ⟨a,b⟩ ⟨x,y⟩
    simp only [stack,Matrix.kronecker_apply,Matrix.transpose_apply,
      Matrix.conjTranspose_smul,Matrix.smul_apply,smul_eq_mul]
    rw [show (star phaseCoeff * Aᴴ a x) * (phaseCoeff * A y b) =
      (star phaseCoeff * phaseCoeff) * (Aᴴ a x * A y b) by ring,hphaseCoeff,one_mul]
  dsimp only
  rw [chart,Slot.Hilbert.space_chart_canonical,column,stackPhase,reversePhase,
    Matrix.conjTranspose_mul,inverse]
  change stack (U * kron X) (kron Z * Uᴴ) * canonicalSlot i *
    stack (kron Z * Uᴴ) (U * kron X) = _
  refine product_frame_slot U Uᴴ X Z (fun t => (xz t).trans ?_) (fun t => (zx t).trans ?_) units i <;>
    congr!

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
