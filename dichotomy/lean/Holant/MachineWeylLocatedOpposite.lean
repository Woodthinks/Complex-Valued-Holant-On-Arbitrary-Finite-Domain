import Holant.MachineWeylLocated
import Holant.ClassicalFiniteMirror
import Holant.MachineWeylOpposite

/-! The located register of the opposite Pauli packet is the true
transpose of the original located register in matrix coordinates. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Projective

open Matrix Channel Gauge Oracle.Chart

variable {X G : Type} [Fintype X] [DecidableEq X] [Fintype G] [AddCommGroup G]
  (T : Projective X G)

theorem changed_outer (V : Rot X) (i : G) :
    T.changed V.val V.valᴴ i = (Fintype.card X : ℂ)⁻¹ • outer (V.val * T.U i * V.valᴴ) := by
  have e := (T.moved_pair i (rot_right V) (rot_left V)).rep
  have hDual : V.valᴴᵀ * T.dualLine i * V.valᵀ = (V.val * T.U i * V.valᴴ)ᴴᵀ := by
    simp only [dualLine,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [hDual] at e
  exact e

theorem changed_transposed (V : Rot X) :
    T.transposed.changed (FiniteForm.opposite V).val (FiniteForm.opposite V).valᴴ =
      Weyl.opposite (T.changed V.val V.valᴴ) := by
  funext i
  have h : (FiniteForm.opposite V).val * T.transposed.U i * (FiniteForm.opposite V).valᴴ =
      (V.val * T.U i * V.valᴴ)ᵀ := by
    rw [T.transposed_U]
    change V.valᴴᵀ * (T.U i)ᵀ * V.valᴴᵀᴴ = _
    simp only [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,Matrix.conjTranspose_conjTranspose,
      Matrix.transpose_mul,Matrix.mul_assoc]
  rw [changed_outer,h,Weyl.opposite,changed_outer]
  rfl

end Holant.Pauli.Projective
