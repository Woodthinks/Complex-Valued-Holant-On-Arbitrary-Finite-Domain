import Holant.MachineRouteRawSlotOrientation
import Holant.MachineTerminalSlotUnitExtension

/-! Undo the physical port frame on either side of a wire; the reversed
side has the explicit rational spectator normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)]

theorem stack_transpose_rect {B C : Type} (U : Matrix B C K) (V : Matrix C B K) :
    (stack U V)ᵀ = stack Uᵀ Vᵀ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rfl

/-- Reversal exchanges the primal and dual coordinates and transposes
both. In a mask inclusion these are already transpose partners. -/
theorem oriented_frame (g h : Matrix D D K) (hg : h * g = 1)
    (U : Matrix D (Word A) K) (V : Matrix (Word A) D K) (i : I)
    (unit : (Fintype.card (Rest A i) : K) ≠ 0) (side : Bool) :
    let F := stack (g * U) (V * h) * slotEmbedding (A:=A) (K:=K) i
    let B := slotReadback (A:=A) (K:=K) i * stack (V * h) (g * U)
    let left := if side then stack gᵀ hᵀ else stack h g
    let right := if side then stack hᵀ gᵀ else stack g h
    let scale : K := if side then (Fintype.card (Rest A i) : K)⁻¹ else 1
    left * (if side then Bᵀ else F) =
      scale • ((if side then stack Vᵀ Uᵀ else stack U V) * slotEmbedding (A:=A) (K:=K) i) ∧
    (if side then Fᵀ else B) * right =
      scale⁻¹ • (slotReadback (A:=A) (K:=K) i * (if side then stack Uᵀ Vᵀ else stack V U)) := by
  let E := slotEmbedding (A:=A) (K:=K) i
  let R := slotReadback (A:=A) (K:=K) i
  have cancel₁ : stack h g * (stack (g * U) (V * h) * E) = stack U V * E := by
    rw [← Matrix.mul_assoc,stack_mul,← Matrix.mul_assoc h g U,hg,Matrix.one_mul,
      Matrix.mul_assoc V h g,hg,Matrix.mul_one]
  have cancel₂ : (R * stack (V * h) (g * U)) * stack g h = R * stack V U := by
    rw [Matrix.mul_assoc,stack_mul,Matrix.mul_assoc V h g,hg,Matrix.mul_one,
      ← Matrix.mul_assoc h g U,hg,Matrix.one_mul]
  cases side
  · simpa only [Bool.false_eq_true,ite_false,one_smul,inv_one] using And.intro cancel₁ cancel₂
  · have left := congrArg Matrix.transpose cancel₂
    have right := congrArg Matrix.transpose cancel₁
    simp only [R,Matrix.transpose_mul,stack_transpose_rect,slotReadback_transpose,
      Matrix.mul_smul] at left
    simp only [E,Matrix.transpose_mul,stack_transpose_rect,slotEmbedding_transpose i unit,
      Matrix.smul_mul] at right
    constructor
    · simpa only [ite_true,Matrix.transpose_mul,stack_transpose_rect,
        slotReadback_transpose,Matrix.mul_smul] using left
    · simpa only [ite_true,Matrix.transpose_mul,stack_transpose_rect,
        slotEmbedding_transpose i unit,Matrix.smul_mul,inv_inv] using right

theorem oriented_mask_frame (g h : Matrix D D K) (hg : h * g = 1)
    (U : Matrix D (Word A) K) (i : I)
    (unit : (Fintype.card (Rest A i) : K) ≠ 0) (side : Bool) :
    let F := stack (g * U) (Uᵀ * h) * slotEmbedding (A:=A) (K:=K) i
    let B := slotReadback (A:=A) (K:=K) i * stack (Uᵀ * h) (g * U)
    let left := if side then stack gᵀ hᵀ else stack h g
    let right := if side then stack hᵀ gᵀ else stack g h
    let scale : K := if side then (Fintype.card (Rest A i) : K)⁻¹ else 1
    left * (if side then Bᵀ else F) = scale • (stack U Uᵀ * slotEmbedding (A:=A) (K:=K) i) ∧
      (if side then Fᵀ else B) * right = scale⁻¹ • (slotReadback (A:=A) (K:=K) i * stack Uᵀ U) := by
  simpa only [Matrix.transpose_transpose,ite_self] using oriented_frame g h hg U Uᵀ i unit side

end Holant.Oracle.Chart.JointFrame
