import Holant.ResidueEmpiricalChart
import Holant.MachineScanToralGates
import Holant.MachineScanPrimalSpin

/-! The empirical local ket has integral primal and dual coordinates
up to a unitary scalar. The local frame adjustment fixes the port
being read and its effect on an arbitrary scan mask. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Pauli Cook.Directed Channel.Filtration Descent
open Channel.Filtration.Physical (Input)
open Channel.Filtration.ReplayOp
open Pauli.Sites.Selection (filteredAt)
open scoped Classical Kronecker

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I} (n : NormalModel pin b M L extra y)

theorem empirical_probe_frames :
    ∃ U : (Σ w,I w) → Channel.Op D,
      (∀ p,(U p)ᴴ * U p = 1) ∧
      (∀ p q,pin q = ((pin p).1,!(pin p).2) → U q = (U p)ᴴᵀ) ∧
      ∀ w (i : I w), ∃ (z : n.scan.r.PhaseList) (c : ℂ),
        star c * c = 1 ∧ n.scan.r.varying U z ⟨w,i⟩ = U ⟨w,i⟩ ∧
        Spin.M (n.scan.r.varying U z) w *ᵥ filteredAt n.scan.r n.scan.w w =
          c • complexify n.place n.empiricalPrimal w ∧
        ∀ p (W : n.restart.sites.Profile p) (mask : Finset W.L.I),
          Channel.expand (n.scan.r.varying U z p ⊗ₖ n.scan.r.varying U z p) (W.L.gate mask) =
            Channel.expand (U p ⊗ₖ U p) (W.L.gate mask) := by
  obtain ⟨U,iso,paired,_,primal⟩ := n.empirical_spin
  refine ⟨U,iso,paired,fun w i => ?_⟩
  obtain ⟨z,same,c,hc,h⟩ := n.scan.r.varying_shift U (n.phase w) (n.scan.w w) i 0
  refine ⟨z,c,hc,?_,?_,fun p W mask => n.scan.r.varying_grid_gate n.restart.valid W z U mask⟩
  · rwa [n.scan.r.varying_zero] at same
  · exact h.trans (congrArg (c • ·) (primal w))

end Holant.Many.Restart.EmpiricalScan.NormalModel

namespace Holant.Oracle.Chart.Purify
open Matrix Channel Pauli Channel.Filtration Channel.Filtration.ReplayOp
open scoped Classical Kronecker

variable {X Y R I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype R]
  [Fintype I] (e : X ≃ Y × R) (A B : Channel.Op (Pair X)) (x : X → ℂ)
  (S : I → Channel.Op X) {c : ℂ}

omit [Fintype Y] [Fintype I] in
theorem table_phase (h : star c * c = 1) :
    table e A B (c • x) S = table e A B x S := by
  funext i
  unfold table
  rw [Matrix.mulVec_smul,Spin.phase_test _ h]

end Holant.Oracle.Chart.Purify
