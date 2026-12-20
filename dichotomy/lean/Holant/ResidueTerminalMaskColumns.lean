import Holant.ResidueTerminalScalar
import Holant.ScalarSectorGaugeColumns
import Holant.MachineTerminalProductFrameSlot

/-! The actual playback columns at a selected sector equal the native
mask inclusion followed by the physical product of slot rotations. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
open Channel.Filtration.ReplayOp Channel.Filtration.Controlled
open Pauli.Sites.Selection
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Physical.Input k D I} {n : NormalModel pin b M L E y}
  (P : n.Playback)

/-- Within a sector the gauge phase is scalar; the remaining change is
the actual product of physical slot frames. -/
theorem source_sector_columns (c : C) (j : n.scan.Selection.J (headAt pin c)) :
    ∃ phaseCoeff : ℂ,star phaseCoeff * phaseCoeff = 1 ∧
      (P.src (headAt pin c)).g.val * (n.scan.Selection.item (headAt pin c)).L.V j =
        phaseCoeff • (inc ℂ (PartialGrid.slot (n.placement.plan.loc c) j) *
          Sites.Profile.gate (n.placement.slots (headAt pin c)) j) := by
  let p := headAt pin c
  let F := n.placement.slots p
  let V := (n.scan.Selection.item p).L.V j
  let E := inc ℂ (PartialGrid.slot (n.placement.plan.loc c) j)
  let α : (Matrix D D ℂ)ˣ := match n.gauge with
    | none => 1
    | some a => Physical.angleDiagonal (n.placement.plan.sectorAngle a c)
  let phaseCoeff : ℂ := match n.gauge with
    | none => 1
    | some a => angleUnit (a c j)
  have phase : star phaseCoeff * phaseCoeff = 1 := by
    cases hg : n.gauge with
    | none => simp [phaseCoeff,hg]
    | some a => simpa only [phaseCoeff,hg] using angleUnit_star (a c j)
  have inclusion : α.val * E = phaseCoeff • E := by
    cases hg : n.gauge with
    | none => simp [α,phaseCoeff,E,hg]
    | some a => simpa [α,phaseCoeff,E,hg] using n.placement.plan.sectorAngle_inclusion a c j
  have restricted : (P.src p).g.val * (V * (Sites.Profile.gate F j)ᴴ) = α.val * E := by
    ext x z
    have h := congrFun (congrFun (P.source_basis_columns c) x) ⟨j,z⟩
    simp only [Sites.Profile.basis,Matrix.mul_apply] at h
    simp only [Matrix.mul_apply]
    exact h
  refine ⟨phaseCoeff,phase,?_⟩
  rw [← Matrix.mul_assoc] at restricted
  have eq := congrArg (fun A => A * Sites.Profile.gate F j) (restricted.trans inclusion)
  rw [Matrix.mul_assoc,Sites.Profile.gate_iso,Matrix.mul_one,Matrix.smul_mul] at eq
  exact eq

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
