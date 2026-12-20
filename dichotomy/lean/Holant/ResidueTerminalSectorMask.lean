import Holant.ResidueBookedEvaluation
import Holant.PackedTerminalTrace
import Holant.ScalarEmpiricalResidue
import Holant.ResidueTerminalAlphabet
import Holant.ClassicalRouteCatalogTransport
import Holant.MachineRouteRegroupedSupport

/-! The numerical terminal projectors name the same scalar table as
the displayed complex wire sectors. -/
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

theorem source_basis_columns (c : C) :
    let p := headAt pin c
    let α : (Matrix D D ℂ)ˣ := match n.gauge with
      | none => 1
      | some a => Physical.angleDiagonal (n.placement.plan.sectorAngle a c)
    (P.src p).g.val * Sites.Profile.basis (n.placement.slots p) =
      α.val * inc ℂ (n.placement.plan.loc c) := by
  let p := headAt pin c
  let α : (Matrix D D ℂ)ˣ := match n.gauge with
    | none => 1
    | some a => Physical.angleDiagonal (n.placement.plan.sectorAngle a c)
  have atHead : ∀ g : Many.Group C D, Sites.matrixAtPort pin g p = (g c).val := by
    intro g
    rw [Sites.matrixAtPort,show pin p = (c,false) from pin.apply_symm_apply _]
    rfl
  have gauged : Sites.matrixAtPort pin n.fitted.u p =
      α.val * Sites.matrixAtPort pin n.placement.plan.u p := by
    simp only [atHead]
    cases ha : n.gauge <;> simp [α,ha,fitted,Placed.fittedWithGauge,Placed.frames]
  have original := n.placement.plan.shows c
  let F := n.placement.slots p
  let A := n.restart.sites.rotated n.scan.r.Q p
  change P.U p * Sites.Profile.basis F = _
  calc
    _ = ((P.U p * A) * Aᴴ) * Sites.Profile.basis F := by
      rw [Matrix.mul_assoc (P.U p) A,Sites.Profile.active_rotated,← Sites.Profile.basis_proj F]
      simp only [Matrix.mul_assoc,Sites.Profile.basis_iso,Matrix.mul_one]
    _ = _ := by
      rw [P.columns p,gauged]
      change (((α.val * Sites.matrixAtPort pin n.placement.plan.u p) * n.restart.sites.codeMatrix p) * Aᴴ) *
        Sites.Profile.basis F = _
      simp only [physicalColumns,Matrix.mul_assoc] at original
      simp only [Matrix.mul_assoc]
      rw [← original]

theorem sector_mask (c : C) (j : n.scan.Selection.J (headAt pin c)) :
    Controlled.conj (P.src (headAt pin c)).g ((n.scan.Selection.item (headAt pin c)).E j) =
      Matrix.diagonal (fun x => if n.placement.plan.mask c j x then 1 else 0) := by
  let p := headAt pin c
  let U := (P.src p).g
  let α : (Matrix D D ℂ)ˣ := match n.gauge with
    | none => 1
    | some a => Physical.angleDiagonal (n.placement.plan.sectorAngle a c)
  let Q := α⁻¹ * U
  have hα : α.invᴴ = α.val := by
    cases ha : n.gauge with
    | none => simp [α,ha]
    | some a =>
      simp only [α,ha]
      rw [← Physical.angleDiagonal_adjoint,Matrix.conjTranspose_conjTranspose]
  have hQ : Q.inv = Q.valᴴ := by
    change U.inv * α.val = (α.inv * U.val)ᴴ
    rw [Matrix.conjTranspose_mul,hα]
    rfl
  let F := n.placement.slots p
  have column : U.val * Sites.Profile.basis F = α.val * inc ℂ (n.placement.plan.loc c) :=
    P.source_basis_columns c
  have showQ : Q.val * Sites.Profile.basis F = inc ℂ (n.placement.plan.loc c) := by
    change (α.inv * U.val) * Sites.Profile.basis F = _
    rw [Matrix.mul_assoc,column,← Matrix.mul_assoc,α.inv_val,Matrix.one_mul]
  have mask := n.placement.plan.mask_of_frame c Q hQ showQ j
  have factor : α * Q = U := by simp [Q]
  change U.val * _ * U.inv = _
  rw [← factor]
  cases ha : n.gauge with
  | none => simpa [α,ha] using mask
  | some a =>
    have eq : α = Physical.angleDiagonal (n.placement.plan.sectorAngle a c) := by simp [α,ha]
    rw [eq]
    exact Physical.angleDiagonal_conjugates (n.placement.plan.sectorAngle a c) Q _ _ mask

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
