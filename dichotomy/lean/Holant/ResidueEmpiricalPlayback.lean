import Holant.MachineScanFramedProbe
import Holant.ResidueEmpiricalSymmetry
import Holant.ResidueEmpiricalProbe

/-! The paired basis is fixed along physical wires. Each probe may
rotate the spectator ports and apply its local incidence corrections. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent Oracle.Chart.Transfer
open Channel.Filtration.ReplayOp
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection (filteredAt)
open scoped Classical Kronecker

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I} (n : NormalModel pin b M L extra y)

structure Playback where
  U : (Σ w,I w) → Channel.Op D
  unitary : ∀ p,(U p)ᴴ * U p = 1
  paired : ∀ p q,pin q = ((pin p).1,!(pin p).2) → U q = (U p)ᴴᵀ
  columns : ∀ p, U p * n.restart.sites.rotated n.scan.r.Q p =
    Sites.matrixAtPort pin n.fitted.u p * n.restart.sites.codeMatrix p
  primal : ∀ w, Spin.M U w *ᵥ n.scan.r.updated n.scan.w n.phase w =
    complexify n.place n.empiricalPrimal w

theorem exists_playback : Nonempty n.Playback := by
  obtain ⟨U,unitary,paired,columns,primal⟩ := n.empirical_spin
  exact ⟨⟨U,unitary,paired,columns,primal⟩⟩

namespace Playback

variable {n} (P : n.Playback)

def src (p : Σ w,I w) : View ℂ D := View.ofIsometry (P.U p) (P.unitary p)

theorem src_paired (p q : Σ w,I w) (h : pin q = ((pin p).1,!(pin p).2)) :
    P.src q = (P.src p).dual := by
  have eq : (P.src q).g = (P.src p).dual.g := by
    apply Units.ext
    exact P.paired p q h
  have wt : (P.src q).w = (P.src p).dual.w := by
    change (0 : D → ℝ) = -0
    rw [neg_zero]
  exact congrArg₂ View.mk eq wt

def basis (_P : n.Playback) (u : Physical.Group k C D) (p : Σ w,I w) : BasisMap D D k :=
  BasisMap.fromUnit (Physical.atVertex pin u p.1 p.2)

theorem basis_paired (u : Physical.Group k C D) (p q : Σ w,I w)
    (h : pin q = ((pin p).1,!(pin p).2)) :
    P.basis u q = (P.basis u p).dual := by
  unfold basis Physical.atVertex Physical.edge Physical.dual
  rw [h]
  cases (pin p).2 <;> simp [BasisMap.fromUnit,BasisMap.dual,Triangular.flip]

def frame (u : Physical.Group k C D) (p : Σ w,I w) : ChartFrame D D k := ⟨P.src p,P.basis u p⟩

theorem frame_paired (u : Physical.Group k C D) (p : Σ w,I w) :
    P.frame u (n.restart.sites.σ p) = (P.frame u p).dual := by
  have h : pin (n.restart.sites.σ p) = ((pin p).1,!(pin p).2) :=
    Many.Local.apply_other pin p
  exact congrArg₂ ChartFrame.mk (P.src_paired p _ h) (P.basis_paired u p _ h)

theorem gate_commutes (p : Σ w,I w) (W : n.restart.sites.Profile p) (s : Finset W.L.I)
    (T : Matrix (D × D) (D × D) k)
    (h : Along n.place (Controlled.conj ((P.src p).pair (P.src p)).g (W.L.gate s)) T) :
    Commute ((n.empiricalGauge p.1 p.2).val ⊗ₖ (n.empiricalGauge p.1 p.2).val) T := by
  apply n.incidence_pair_commute p h
  unfold src
  rw [((View.ofIsometry_isometry _ (P.unitary p)).pair
    (View.ofIsometry_isometry _ (P.unitary p))).change]
  exact n.incidence_mask_stable P.U P.columns p W s

theorem active_commutes (p : Σ w,I w) (W : n.restart.sites.Profile p) (T : Matrix D D k)
    (h : Along n.place (Controlled.conj (P.src p).g (n.restart.sites.active p)) T) :
    Commute (n.empiricalGauge p.1 p.2).val T := by
  apply n.incidence_commute p h
  unfold src
  rw [(View.ofIsometry_isometry _ (P.unitary p)).change]
  exact n.incidence_active_stable P.U P.columns p W

structure Probe (p : Σ w,I w) where
  view : I p.1 → View ℂ D
  unitary : ∀ j,(view j).Isometry
  target : view p.2 = P.src p
  phase : ℂ
  unitPhase : star phase * phase = 1
  primal : (View.portProduct view).g.val *ᵥ (phase • filteredAt n.scan.r n.scan.w p.1) =
    complexify n.place n.empiricalPrimal p.1
  gate : ∀ j (W : n.restart.sites.Profile ⟨p.1,j⟩) (s : Finset W.L.I),
    Controlled.conj ((view j).pair (view j)).g (W.L.gate s) =
      Controlled.conj ((P.src ⟨p.1,j⟩).pair (P.src ⟨p.1,j⟩)).g (W.L.gate s)

theorem exists_probe (p : Σ w,I w) : Nonempty (P.Probe p) := by
  obtain ⟨w,i⟩ := p
  obtain ⟨z,same,c,hc,h⟩ := n.scan.r.varying_shift P.U (n.phase w) (n.scan.w w) i 0
  have eq : n.scan.r.varying P.U z ⟨w,i⟩ = P.U ⟨w,i⟩ := by
    rwa [n.scan.r.varying_zero] at same
  let mat := n.scan.r.varying P.U z
  let hmat := n.scan.r.varying_iso P.U P.unitary z
  let view (j : I w) := View.ofIsometry (mat ⟨w,j⟩) (hmat ⟨w,j⟩)
  have hv (j : I w) := View.ofIsometry_isometry (mat ⟨w,j⟩) (hmat ⟨w,j⟩)
  refine ⟨⟨view,hv,?_,star c,?_,?_,?_⟩⟩
  · exact congrArg (fun g => View.mk g (0 : D → ℝ)) (Units.ext eq)
  · rw [star_star,mul_comm,hc]
  · change (Spin.M mat w) *ᵥ (star c • filteredAt n.scan.r n.scan.w w) = _
    rw [Matrix.mulVec_smul,h,smul_smul,hc,one_smul]
    exact P.primal w
  · intro j W s
    unfold src
    rw [((hv j).pair (hv j)).change,
      ((View.ofIsometry_isometry _ (P.unitary ⟨w,j⟩)).pair
        (View.ofIsometry_isometry _ (P.unitary ⟨w,j⟩))).change]
    exact n.scan.r.varying_grid_gate n.restart.valid W z P.U s

variable {K : Type} [Field K] [Algebra K k] (u : Physical.Group k C D)
  {t : Input K D I} {a : W → k}
  (live : ∀ w,a w ≠ 0)
  (actual : ∀ w, algebraMap K k ∘ t w = a w •
    Local.action (Local.plain (Physical.atVertex pin u w * n.empiricalGauge w))
      (reduce n.place n.empiricalPrimal w))

def probeLocal {p : Σ w,I w} (Q : P.Probe p) :=
  LocalView.of_action (Physical.atVertex pin u p.1 * n.empiricalGauge p.1) p.2
    (n.empiricalPrimal p.1) (n.empiricalDual p.1) Q.primal.symm
    ((n.empiricalDual_eq p.1).trans (congrArg star Q.primal.symm)) (live p.1) (actual p.1)

end Playback
end Holant.Many.Restart.EmpiricalScan.NormalModel
