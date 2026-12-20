import Holant.ResidueTerminalPacketRaw
import Holant.ChannelFlagScanChart
import Holant.MachineRouteJointSlotVisits
import Holant.MachineTerminalStandardAlgebra

/-! The physical Hilbert slot embedding is the same raw matrix as the
joint frame's slotEmbedding, including its spectator normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Channel.Filtration.Controlled.Axes (axis axis_at axis_away)
open Matrix Channel Channel.Filtration.ReplayOp Oracle.Chart.JointFrame Oracle.Chart.Weyl
open scoped Classical

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)] [∀ i,Nonempty (A i)]
  (U : Matrix D (Word A) ℂ) (i : I)

omit [(i : I) → Fintype (A i)] in
theorem axis_eq_joint (M : Matrix (A i) (A i) ℂ) :
    axis i M = slotMatrix i M := by
  rw [slotMatrix_kernel]
  ext x y
  by_cases same : ∀ j,j ≠ i → x j = y j
  · rw [axis_at i M x y same]
    simp only [Pauli.Change.kernel,Matrix.of_apply,Finset.mem_compl,Finset.mem_singleton]
    rw [ite_eq_left same]
    rfl
  · rw [axis_away i M x y same]
    simp only [Pauli.Change.kernel,Matrix.of_apply,Finset.mem_compl,Finset.mem_singleton]
    rw [ite_eq_right same]

omit [Fintype D] [DecidableEq D] in
/-- `raw` is exactly the unnormalised joint slot inclusion. -/
theorem raw_chart_joint :
    raw (Slot.chart U i) = stack U Uᴴ * slotEmbedding i := by
  apply Matrix.ext_iff_mulVec.mpr
  intro f
  let M : Matrix (A i) (A i) ℂ := fun a b => f (a,b)
  have flatM : flat M = f := by funext ⟨a,b⟩; rfl
  rw [← flatM,← Matrix.mulVec_mulVec,slotEmbedding_flat,← flat_stack]
  change raw (Slot.chart U i) *ᵥ Channel.pack M = _
  rw [applied]
  rw [action_in_chart,axis_eq_joint,Channel.expand]
  rfl

omit [Fintype D] [DecidableEq D] in
/-- This is the exact physical packet matrix used by the route slot,
not merely an equality of projector ranges. -/
theorem packetLine_joint_slot {G : Type} [Fintype G] [AddCommGroup G]
    (T : Projective (A i) G) (j : G) :
    packetLine (Slot.chart U i) T j =
      (stack U Uᴴ * slotEmbedding (A := A) (K := ℂ) i) * T.lineProjector j *
        (slotReadback (A := A) (K := ℂ) i * stack Uᴴ U) := by
  rw [packetLine_raw,raw_chart_joint,Matrix.conjTranspose_mul]
  have star : (stack U Uᴴ)ᴴ = stack Uᴴ U := by
    ext ⟨a,b⟩ ⟨x,y⟩
    simp [stack,Matrix.transpose_apply,Matrix.conjTranspose_apply]
  have realEmb : (slotEmbedding (A := A) i (K := ℂ))ᴴ = (slotEmbedding (A := A) i)ᵀ := by
    ext x y
    simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,slotEmbedding,Matrix.submatrix_apply,binaryEmbedding]
    split <;> simp
  have card : Fintype.card (Slot.rest A i) = Fintype.card (Rest A i) := by
    have h := Fintype.card_congr ((Slot.separate A i).symm.trans (Equiv.piSplitAt i A))
    rw [Fintype.card_prod,Fintype.card_prod] at h
    exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h
  rw [star,realEmb,slotReadback,Matrix.smul_mul,card]

end Holant.Pauli.Slot.Hilbert
