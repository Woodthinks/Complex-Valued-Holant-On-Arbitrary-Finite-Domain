import Holant.ResidueTerminalPacketJointSlot
import Holant.MachineTerminalProductFrameSlot

/-! A physical slot space is the canonical trace projector of its
product coordinates, transported through the sector columns. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Oracle.Chart.JointFrame Oracle.Chart.Weyl
open scoped Classical

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] [∀ i,DecidableEq (A i)]

omit [Fintype D] [DecidableEq D] in
/-- The physical chart and the canonical slot projector use the same
partial-trace coordinates. -/
theorem space_chart_canonical (U : Matrix D (Word A) ℂ) (i : I) :
    space (Slot.chart U i) =
      stack U Uᴴ * canonicalSlot (A:=A) (K:=ℂ) i * stack Uᴴ U := by
  have nonzero : (Fintype.card (Slot.rest A i) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have square : factor (Slot.rest A i) * factor (Slot.rest A i) =
      (Fintype.card (Slot.rest A i) : ℂ)⁻¹ := by
    apply mul_right_cancel₀ nonzero
    rw [unit,inv_mul_cancel₀ nonzero]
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
  rw [space,lift,Matrix.conjTranspose_smul,real,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,square,raw_chart_joint,Matrix.conjTranspose_mul,
    star,realEmb,card,canonicalSlot,slotReadback]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

end Holant.Pauli.Slot.Hilbert
