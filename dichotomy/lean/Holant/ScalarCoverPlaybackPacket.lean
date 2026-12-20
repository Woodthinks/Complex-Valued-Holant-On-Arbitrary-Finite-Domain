import Holant.ResidueTerminalRawProductGauge
import Holant.ResidueTerminalPacketJointSlot
import Holant.MachineRelayCut

/-! The physical playback of an individual line projector has the
same non-normalized slot columns as its sector. The conjugate transpose
on the right retains the precise spectator normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Oracle.Chart.JointFrame Oracle.Chart.Weyl
open scoped Classical

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)] [∀ i,Nonempty (A i)]

omit [DecidableEq D] in
theorem packetLine_playback
    (g : Matrix D D ℂ) (U E : Matrix D (Word A) ℂ)
    (X : ∀ i,Matrix (A i) (A i) ℂ) (unitary : ∀ i,X i * (X i)ᴴ = 1)
    (c : ℂ) (phase : star c * c = 1) (columns : g * U = c • (E * kron X))
    (i : I) {G : Type} [Fintype G] [AddCommGroup G] (T : Projective (A i) G) (j : G) :
    stack g gᴴ * packetLine (Slot.chart U i) T j * stack gᴴ g =
      (stack E Eᴴ * slotEmbedding (A:=A) (K:=ℂ) i) * T.changed (X i) (X i)ᴴ j *
        (slotReadback (A:=A) (K:=ℂ) i * stack Eᴴ E) := by
  have left := raw_chart_playback_gauge g U E X unitary c phase columns i
  rw [raw_chart_slotEmbedding] at left
  have stackAdj {Y Z : Type} [Fintype Y] [Fintype Z]
      (V : Matrix Y Z ℂ) (W : Matrix Z Y ℂ) : (stack V W)ᴴ = stack Vᴴ Wᴴ := by
    ext ⟨a,b⟩ ⟨u,v⟩
    simp [stack,Matrix.transpose_apply,Matrix.conjTranspose_apply]
  have embAdj : (slotEmbedding (A:=A) (K:=ℂ) i)ᴴ = (slotEmbedding (A:=A) (K:=ℂ) i)ᵀ := by
    ext ⟨a,b⟩ ⟨x,y⟩
    simp [slotEmbedding,binaryEmbedding,Matrix.conjTranspose_apply,Matrix.transpose_apply]
  have dual := congrArg Matrix.conjTranspose left
  simp only [Matrix.conjTranspose_mul,stackAdj,Matrix.conjTranspose_conjTranspose,embAdj] at dual
  have right : (slotReadback (A:=A) (K:=ℂ) i * stack Uᴴ U) * stack gᴴ g =
      stack (X i)ᴴ (X i) * (slotReadback (A:=A) (K:=ℂ) i * stack Eᴴ E) := by
    simp only [slotReadback,Matrix.smul_mul,Matrix.mul_smul,dual]
  rw [packetLine_joint_slot,← Matrix.mul_assoc (stack g gᴴ),← Matrix.mul_assoc (stack g gᴴ),
    left,Matrix.mul_assoc _ _ (stack gᴴ g),right]
  simp only [Projective.changed,Matrix.mul_assoc]
  rfl

end Holant.Pauli.Slot.Hilbert
