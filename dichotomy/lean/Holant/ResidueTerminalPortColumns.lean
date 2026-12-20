import Holant.ResidueTerminalMaskColumns
import Holant.ChannelFlagPortReads

/-! Local sector columns at either endpoint of a physical wire. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
open Channel.Filtration.ReplayOp Channel.Filtration.Controlled Channel.Filtration.Physical
open Pauli.Sites.Selection
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Physical.Input k D I} {n : NormalModel pin b M L E y}
  (P : n.Playback)

/-- Compare playback and viewed columns at a physical incidence using
the same frame change on that incidence. -/
theorem port_basis_columns (q : Σ w,I w) (A : Matrix D D ℂ)
    (frame : Sites.matrixAtPort pin n.fitted.u q =
      A * Sites.matrixAtPort pin n.placement.plan.u q) :
    (P.src q).g.val * Sites.Profile.basis (n.placement.slots q) =
      A * inc ℂ (n.placement.viewed.loc q) := by
  let F := n.placement.slots q
  let R := n.restart.sites.rotated n.scan.r.Q q
  let B := n.placement.viewed
  have left : P.U q * Sites.Profile.basis F = (P.U q * R) * Rᴴ * Sites.Profile.basis F := by
    rw [Matrix.mul_assoc (P.U q) R,Sites.Profile.active_rotated,← Sites.Profile.basis_proj F]
    simp only [Matrix.mul_assoc,Sites.Profile.basis_iso,Matrix.mul_one]
  have right : B.U q * Sites.Profile.basis F = (B.U q * R) * Rᴴ * Sites.Profile.basis F := by
    rw [Matrix.mul_assoc (B.U q) R,Sites.Profile.active_rotated,← Sites.Profile.basis_proj F]
    simp only [Matrix.mul_assoc,Sites.Profile.basis_iso,Matrix.mul_one]
  change P.U q * Sites.Profile.basis F = A * inc ℂ (B.loc q)
  rw [left,P.columns q,frame,Matrix.mul_assoc A,← B.cols q,Matrix.mul_assoc A,Matrix.mul_assoc A,
    ← right,B.port]

/-- Restricting the same local column equation to one sector produces
the product of its mask inclusion and its physical slot rotations. -/
theorem port_sector_columns (q : Σ w,I w) (j : n.scan.Selection.J q)
    (A : Matrix D D ℂ) (phaseCoeff : ℂ)
    (frame : Sites.matrixAtPort pin n.fitted.u q =
      A * Sites.matrixAtPort pin n.placement.plan.u q)
    (phase : A * inc ℂ (PartialGrid.slot (n.placement.viewed.loc q) j) =
      phaseCoeff • inc ℂ (PartialGrid.slot (n.placement.viewed.loc q) j)) :
    (P.src q).g.val * (n.scan.Selection.item q).L.V j =
      phaseCoeff • (inc ℂ (PartialGrid.slot (n.placement.viewed.loc q) j) *
        Sites.Profile.gate (n.placement.slots q) j) := by
  let F := n.placement.slots q
  let V := (n.scan.Selection.item q).L.V j
  let U := inc ℂ (PartialGrid.slot (n.placement.viewed.loc q) j)
  have restricted : (P.src q).g.val * (V * (Sites.Profile.gate F j)ᴴ) = A * U := by
    ext x z
    have h := congrFun (congrFun (P.port_basis_columns q A frame) x) ⟨j,z⟩
    simp only [Sites.Profile.basis,Matrix.mul_apply] at h ⊢
    exact h
  rw [← Matrix.mul_assoc] at restricted
  have eq := congrArg (fun T => T * Sites.Profile.gate F j) (restricted.trans phase)
  rw [Matrix.mul_assoc,Sites.Profile.gate_iso,Matrix.mul_one,Matrix.smul_mul] at eq
  exact eq

/-- The diagonal correction on the selected physical side. -/
def portPhaseMatrix (_P : n.Playback) (q : Σ w,I w) : Matrix D D ℂ :=
  match n.gauge with
  | none => 1
  | some a =>
    let angle := n.placement.plan.sectorAngle a (pin q).1
    Matrix.diagonal (fun x => angleUnit (if (pin q).2 then -angle x else angle x))

def portSectorPhase (_P : n.Playback) (q : Σ w,I w) (j : n.scan.Selection.J q) : ℂ :=
  match n.gauge with
  | none => 1
  | some a =>
    let angle := a (pin q).1 ((n.placement.viewed.rename q).block j)
    angleUnit (if (pin q).2 then -angle else angle)

theorem portPhaseMatrix_frame (q : Σ w,I w) :
    Sites.matrixAtPort pin n.fitted.u q =
      P.portPhaseMatrix q * Sites.matrixAtPort pin n.placement.plan.u q := by
  cases hg : n.gauge with
  | none => simp [portPhaseMatrix,hg,fitted,Placed.fittedWithGauge,Placed.frames]
  | some a =>
    cases side : (pin q).2 <;>
      simp [portPhaseMatrix,hg,side,fitted,Placed.fittedWithGauge,Placed.frames,
        Sites.matrixAtPort,Sites.primal,angleGauge,angleDiagonal,
        Matrix.transpose_mul]

theorem portPhaseMatrix_sector (q : Σ w,I w) (j : n.scan.Selection.J q) :
    P.portPhaseMatrix q * inc ℂ (PartialGrid.slot (n.placement.viewed.loc q) j) =
      P.portSectorPhase q j • inc ℂ (PartialGrid.slot (n.placement.viewed.loc q) j) := by
  cases hg : n.gauge with
  | none => simp [portPhaseMatrix,portSectorPhase,hg]
  | some a =>
    ext x z
    simp only [portPhaseMatrix,portSectorPhase,hg,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
    by_cases h : x = n.placement.viewed.loc q ⟨j,z⟩
    · rw [h]
      have angle := n.placement.plan.sectorAngle_at a (pin q).1
        ((n.placement.viewed.rename q).index ⟨j,z⟩)
      change n.placement.plan.sectorAngle a (pin q).1
        (n.placement.viewed.loc q ⟨j,z⟩) = _ at angle
      rw [angle]
      rfl
    · have zero : inc ℂ (PartialGrid.slot (n.placement.viewed.loc q) j) x z = 0 := by
        change (if x = n.placement.viewed.loc q ⟨j,z⟩ then (1 : ℂ) else 0) = 0
        exact ite_eq_right h
      rw [zero,mul_zero,mul_zero]

theorem portSectorPhase_unit (q : Σ w,I w) (j : n.scan.Selection.J q) :
    star (P.portSectorPhase q j) * P.portSectorPhase q j = 1 := by
  cases hg : n.gauge with
  | none => simp [portSectorPhase,hg]
  | some a =>
    simp only [portSectorPhase,hg]
    exact angleUnit_star _

theorem actual_port_sector_columns (q : Σ w,I w) (j : n.scan.Selection.J q) :
    (P.src q).g.val * (n.scan.Selection.item q).L.V j =
      P.portSectorPhase q j • (inc ℂ (PartialGrid.slot (n.placement.viewed.loc q) j) *
        Sites.Profile.gate (n.placement.slots q) j) :=
  P.port_sector_columns q j (P.portPhaseMatrix q) (P.portSectorPhase q j)
    (P.portPhaseMatrix_frame q) (P.portPhaseMatrix_sector q j)

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
