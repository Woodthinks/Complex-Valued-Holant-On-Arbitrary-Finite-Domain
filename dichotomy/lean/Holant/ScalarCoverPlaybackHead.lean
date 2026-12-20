import Holant.ScalarCoverPlaybackPacket
import Holant.ResidueTerminalMaskColumns
import Holant.ResidueTerminalMaskSlotAlong
import Holant.ChannelFlagRegisteredLineMenu
import Holant.ClassicalTerminalPacketHistory
import Holant.ClassicalFiniteRetained

/-! A marked head projector in the direct catalogue is read in the
physical row frame of the very same point. Its normalized readback
specializes along the normal model's place. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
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



open Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame

variable (c : C) (j : n.scan.Selection.J (headAt pin c))
  (i : (n.scan.Selection.item (headAt pin c)).L.I)
  (marked : (n.scan.Selection.item (headAt pin c)).Marked j i)

local notation "q₀" => (headAt pin c)
local notation "p₀" => (⟨(q₀),j,i⟩ : n.scan.Selection.Point)
local notation "src₀" => (P.src (q₀))
local notation "slot₀" => (PartialGrid.slot (n.placement.plan.loc c) j)
local notation "grid₀" => (n.scan.Selection.item (q₀)).L
local notation "head₀" => (⟨(q₀),⟨⟨j,i⟩,marked⟩⟩ : n.scan.Selection.MarkedHead)
local notation "lines₀" => (n.scan.Selection.headPacketLine
  (Pauli.Sites.Selection.packets n.placement.charts) (head₀))
local notation "mask₀" => (n.placement.rowRegister (p₀) marked)

variable (lineIndex : Fin (n.placement.packet (⟨(headAt pin c),j,i⟩ : n.scan.Selection.Point) marked).n)

theorem head_register_source :
    let U := inc ℂ (slot₀)
    Controlled.conj ((src₀).pair (src₀).dual).g ((lines₀) lineIndex) =
      (stack U Uᵀ * slotEmbedding (A:=(grid₀).T j) (K:=ℂ) i) * (mask₀) lineIndex *
        (slotReadback (A:=(grid₀).T j) (K:=ℂ) i * stack Uᵀ U) := by
  let U := inc ℂ (slot₀)
  let X := fun t => (n.placement.slots (q₀) j t).val
  have unitary (t) : X t * (X t)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (n.placement.slots (q₀) j t).property
  obtain ⟨phase,hphase,column⟩ := P.source_sector_columns c j
  have left := Slot.Hilbert.packetLine_playback (src₀).g.val ((grid₀).V j) U X unitary
    phase hphase column i (n.placement.packet (p₀) marked).T lineIndex
  have adj : Uᴴ = Uᵀ := inc_adjoint (slot₀)
  rw [adj] at left
  exact left

variable {Q : Relay.Label (((n.scan.Selection.item (headAt pin c)).L).T j i) k}

theorem head_register_along {p : ℕ} [CharP k p] (large : Fintype.card D < p)
    (line : Along n.place ((mask₀) lineIndex) Q) :
    let U := inc k (slot₀)
    Along n.place (Controlled.conj ((src₀).pair (src₀).dual).g ((lines₀) lineIndex))
      ((stack U Uᵀ * slotEmbedding (A:=(grid₀).T j) (K:=k) i) * Q *
        (slotReadback (A:=(grid₀).T j) (K:=k) i * stack Uᵀ U)) := by
  obtain ⟨left,right⟩ := Along.mask_slot_frame (A:=(grid₀).T j) n.place (slot₀) i
    (Along.rest_unit_of_embedding (slot₀) i large)
  rw [P.head_register_source c j i marked lineIndex]
  exact (left.mul line).mul right

theorem head_register_push (g : Physical.Group k C D) (Q : Relay.Label ((grid₀).T j i) k) :
    let U := inc k (slot₀)
    let V := (g c).val * U
    let Z := Uᵀ * (g c).inv
    let a := P.basis g (q₀)
    (a.pair a.dual).push ((stack U Uᵀ * slotEmbedding (A:=(grid₀).T j) (K:=k) i) * Q *
        (slotReadback (A:=(grid₀).T j) (K:=k) i * stack Uᵀ U)) =
      (stack V Z * slotEmbedding (A:=(grid₀).T j) (K:=k) i) * Q *
        (slotReadback (A:=(grid₀).T j) (K:=k) i * stack Z V) := by
  let U := inc k (slot₀)
  have basisEq : P.basis g (q₀) = BasisMap.fromUnit (g c) := by
    unfold basis Physical.atVertex Physical.edge Physical.dual
    rw [show pin (q₀) = (c,false) from pin.apply_symm_apply _]
    rfl
  dsimp only
  rw [basisEq]
  let A := stack (g c).val (g c).inv
  let B := stack (g c).inv (g c).val
  let E := slotEmbedding (A:=(grid₀).T j) (K:=k) i
  let R := slotReadback (A:=(grid₀).T j) (K:=k) i
  change A * ((stack U Uᵀ * E) * Q * (R * stack Uᵀ U)) * B = _
  have l : A * stack U Uᵀ = stack ((g c).val * U) (Uᵀ * (g c).inv) := stack_mul _ _ _ _
  have t : stack Uᵀ U * B = stack (Uᵀ * (g c).inv) ((g c).val * U) := stack_mul _ _ _ _
  rw [← Matrix.mul_assoc A,← Matrix.mul_assoc A,← Matrix.mul_assoc A,l,
    Matrix.mul_assoc _ _ B,Matrix.mul_assoc _ _ B,t]

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
