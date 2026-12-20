import Holant.MachineTerminalJointSearch
import Holant.MachineRouteSlotOrientation

/-! Mapping a selected route slot to an extension field preserves the
exact embedding, readback and orientation matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl Oracle.Transfer
open scoped Classical

variable {I D K L : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K] [Field L]
  {A : I → Type} [∀ i,Fintype (A i)] (φ : K →+* L)

theorem stack_map {B C : Type} (U : Matrix B C K) (V : Matrix C B K) :
    (stack U V).map φ = stack (U.map φ) (V.map φ) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [stack,Matrix.transpose_apply,map_mul]

theorem slot_readback_map (i : I) :
    (slotReadback (A := A) (K := K) i).map φ = slotReadback (A := A) (K := L) i := by
  ext x y
  simp only [slotReadback,Matrix.map_apply,Matrix.smul_apply,Matrix.transpose_apply,
    smul_eq_mul,map_mul,map_inv₀,map_natCast]
  exact congrArg (_ * ·) (congrFun (congrFun (slot_embedding_map (A:=A) φ i) y) x)

variable {d : ℕ} {s : Shape I d} {P : Matrix D D K}
  {Q : I → Matrix (D × D) (D × D) K}
  {U : Matrix D (ShapeWord s) K} {V : Matrix (ShapeWord s) D K}
  (h : Fits P Q (shapeSlot s) U V) (i : I) (positive : 0 < (s i).val)
  (unit : (Fintype.card (Rest (ShapeLetter s) i) : K) ≠ 0)

theorem routeShapeSlot_map_U :
    ((h.routeShapeSlot i positive unit).U).map φ = stack (U.map φ) (V.map φ) * slotEmbedding i := by
  simp only [Fits.routeShapeSlot,Matrix.map_mul,stack_map,slot_embedding_map]

theorem routeShapeSlot_map_V :
    ((h.routeShapeSlot i positive unit).V).map φ = slotReadback i * stack (V.map φ) (U.map φ) := by
  simp only [Fits.routeShapeSlot,Matrix.map_mul,stack_map,slot_readback_map]

end Holant.Oracle.Chart.JointFrame
