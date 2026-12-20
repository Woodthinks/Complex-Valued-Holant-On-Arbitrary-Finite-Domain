import Holant.ResidueTerminalPortColumns
import Holant.MachineRegisteredBookProbe
import Holant.ScalarCoverProbeAction

/-! The complex packet chart and the numerical column reader use
the same incidence order. Changes of the physical sector phases
cancel between the ket and dual when restricting the operator. -/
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


open Oracle.Chart.Weyl Oracle.Chart.Transfer Pauli.Sites.Selection.Plan.Viewed
local notation "N" => n.scan.Selection
local notation "B" => n.placement.viewed

theorem probe_frame_incidence (g : Physical.Group k C D) (q : Σ w,I w) :
    probeFrame (pin q).2 (P.frame g (pin.symm ((pin q).1,false))) = P.frame g q := by
  let a := pin.symm ((pin q).1,false)
  cases eq : (pin q).2
  · have same : a = q := pin.injective ((pin.apply_symm_apply _).trans
      (Prod.ext rfl eq.symm))
    exact congrArg (P.frame g) same
  · have paired : pin q = ((pin a).1,!(pin a).2) := by
      rw [show pin a = ((pin q).1,false) from pin.apply_symm_apply _]
      exact Prod.ext rfl eq
    exact (congrArg₂ ChartFrame.mk (P.src_paired a q paired) (P.basis_paired g a q paired)).symm

theorem probe_column (q : Σ w,I w) (j : (N).J q) (a : Change.Config (((N).item q).L.T j)) (r : D) :
    (P.U q * Sites.Profile.basis (n.placement.slots q)) r ⟨j,a⟩ =
      P.portSectorPhase q j * (if r = (B).loc q ⟨j,a⟩ then 1 else 0) := by
  have eq := P.port_basis_columns q _ (P.portPhaseMatrix_frame q)
  have e := P.portPhaseMatrix_sector q j
  change ((P.src q).g.val * Sites.Profile.basis (n.placement.slots q)) r ⟨j,a⟩ = _
  rw [eq]
  exact congrArg (fun T : Matrix D _ ℂ => T r a) e

def probe_phase (v : W) (a : (N).LabelsAt v) : ℂ := ∏ i,P.portSectorPhase ⟨v,i⟩ (a i)

theorem probe_phase_unit (v : W) (a : (N).LabelsAt v) :
    star (P.probe_phase v a) * P.probe_phase v a = 1 := by
  rw [probe_phase,star_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => P.portSectorPhase_unit ⟨v,i⟩ (a i)

theorem probe_chart (v : W) (a : (N).LabelsAt v) :
    Spin.M P.U v * Book.packetChart n.placement.slots v a =
      P.probe_phase v a • inc ℂ ((B).word v a) := by
  ext y x
  have hspin (z : I v → D) : Spin.M P.U v y z =
      ∏ i,P.U ⟨v,i⟩ (y i) (z i) := rfl
  have hchart (z : I v → D) : Book.packetChart n.placement.slots v a z x =
      ∏ i,Sites.Profile.basis (n.placement.slots ⟨v,i⟩) (z i)
        ⟨a i,Slot.Array.group ((N).grids v) a x i⟩ :=
    grouped_entry v a x z
  rw [Matrix.mul_apply]
  simp_rw [hspin,hchart,← Finset.prod_mul_distrib]
  let f (i : I v) (z : D) := P.U ⟨v,i⟩ (y i) z *
    Sites.Profile.basis (n.placement.slots ⟨v,i⟩) z ⟨a i,Slot.Array.group ((N).grids v) a x i⟩
  change (∑ z : I v → D, ∏ i, f i (z i)) = _
  rw [← Fintype.prod_sum f]
  have h (i : I v) : (∑ z, f i z) = P.portSectorPhase ⟨v,i⟩ (a i) *
      if y i = (B).word v a x i then 1 else 0 :=
    P.probe_column ⟨v,i⟩ (a i) _ (y i)
  simp only [h,Finset.prod_mul_distrib,inc,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,probe_phase]
  apply congrArg (_ * ·)
  by_cases same : y = (B).word v a x
  · rw [ite_eq_left same]
    exact Finset.prod_eq_one (fun i _ => ite_eq_left (congrFun same i))
  · rw [ite_eq_right same]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp same
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
