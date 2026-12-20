import Holant.ChannelFlagRegisteredLineMenu
import Holant.MachineFibreLineDiagonal
import Holant.MachineFibreLinePair
import Holant.ResidueTerminalFormalUnitCancel
import Holant.ResidueTerminalPortColumns
import Holant.ScalarCoverPlaybackPacket

/-! Every listed matrix line lies in the chosen slot of its physical
sector. Trivial native units there give exactly the entrance and exit
line comparisons of the selected spin frame. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
  Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl
open Channel.Filtration.ReplayOp Channel.Filtration.Controlled
open Pauli.Sites.Selection
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Physical.Input k D I} {n : NormalModel pin b M L E y}
  (P : n.Playback)
local notation "S" => n.scan.Selection


open Oracle.Chart Oracle.Transfer Pauli.Route
open ClassicalSum.Cycle.Transition

variable (g : Physical.Group k C D) (q : (n.scan.Selection).Formal) (j : (n.scan.Selection).J q.1)
local notation "point₀" => (⟨q.1,j,q.2⟩ : (S).Point)
local notation "chart₀" => (P.frame g q.1)
local notation "packet₀" => (Pauli.Sites.Selection.packets n.placement.charts)
local notation "e₀" => (PartialGrid.slot (n.placement.viewed.loc q.1) j)
local notation "L₀" => ((S).item q.1).L
local notation "U₀" => (stack (inc ℂ e₀) (inc ℂ e₀)ᵀ * slotEmbedding (A:=(L₀).T j) (K:=ℂ) q.2)
local notation "V₀" => (slotReadback (A:=(L₀).T j) (K:=ℂ) q.2 * stack (inc ℂ e₀)ᵀ (inc ℂ e₀))

theorem physical_line_mask {Q : Channel.Op (D × D)} (line : PhysicalLines packet₀ point₀ Q) :
    ∃ R : Channel.Op ((L₀).T j q.2 × (L₀).T j q.2),
      (chart₀).complexSpin.reframe (chart₀).complexSpin Q = U₀ * R * V₀ := by
  obtain ⟨_,⟨marked,i,rfl⟩,rfl⟩ := line
  let U := inc ℂ e₀
  let X := fun t => (n.placement.slots q.1 j t).val
  have unitary (t) : X t * (X t)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (n.placement.slots q.1 j t).property
  have left := Slot.Hilbert.packetLine_playback (P.src q.1).g.val ((L₀).V j) U X unitary
    (P.portSectorPhase q.1 j) (P.portSectorPhase_unit q.1 j) (P.actual_port_sector_columns q.1 j)
    q.2 (n.placement.packet point₀ marked).T i
  have adj : Uᴴ = Uᵀ := inc_adjoint e₀
  rw [adj] at left
  exact ⟨_,left⟩

theorem formal_unit_line (h : ∀ j : (S).J q.1,((S).item q.1).L.T j q.2 → n.place.Aˣ)
    (fixed : ∀ t,h j t = 1) {Q : Channel.Op (D × D)} (line : PhysicalLines packet₀ point₀ Q)
    {F : Type} [Field F] (φ : F →+* k) (R : Relay.Label D F) :
    LineFrame n.place φ (P.formalSpinFrame g q h) Q R ↔
      LineFrame n.place φ (chart₀).routeSpin Q R := by
  apply lineFrame_units (chart₀).routeSpin (P.formalOuterUnit q h)
  obtain ⟨L,eq⟩ := P.physical_line_mask g q j line
  obtain ⟨first,last⟩ := P.formalOuterUnit_cancels n.place.A.subtype q h j
  have e : unitMatrix (fun t => Units.map n.place.A.subtype.toMonoidHom (h j t)) = 1 := by
    rw [unitMatrix_eq]
    simp [fixed]
  have f : unitMatrix (fun t => (Units.map n.place.A.subtype.toMonoidHom (h j t))⁻¹) = 1 := by
    rw [unitMatrix_eq]
    simp [fixed]
  have one : stack (1 : Channel.Op ((L₀).T j q.2)) 1 = 1 := Pauli.Route.Coordinates.C_ident
  rw [e,f,one,Matrix.mul_one] at first
  rw [f,e,one,Matrix.one_mul] at last
  dsimp only [ChartFrame.routeSpin]
  let A := Matrix.diagonal (fun i => n.place.A.subtype (P.formalOuterUnit q h i).val)
  let B := Matrix.diagonal (fun i => n.place.A.subtype ((P.formalOuterUnit q h i)⁻¹).val)
  rw [eq]
  change stack A B * (U₀ * L * V₀) * stack B A = U₀ * L * V₀
  rw [← Matrix.mul_assoc _ _ V₀,← Matrix.mul_assoc _ U₀ L,first,Matrix.mul_assoc _ V₀,last]

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
