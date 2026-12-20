import Holant.MachineRouteJointSlotVisits
import Holant.MachineTerminalJointWordRead

/-! A non-padded slot of a searched joint shape has the exact readable
route lift used by pure transition keys. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Oracle Oracle.Transfer Matrix Weyl
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {d : ℕ} {s : Shape I d} {P : Matrix D D K}
  {Q : I → Matrix (D × D) (D × D) K}
  {U : Matrix D (ShapeWord s) K} {V : Matrix (ShapeWord s) D K}

theorem Fits.shape_positive_of_slot_nonzero (h : Fits P Q (shapeSlot s) U V)
    (i : I) (live : Q i ≠ 0) : 0 < (s i).val := by
  by_contra no
  have zero : (s i).val = 0 := Nat.eq_zero_of_not_pos no
  apply live
  rw [h.slots i]
  simp [shapeSlot,zero]
/-- Other slots may be padded; the selected slot alone must be real. -/
def Fits.routeShapeSlot (h : Fits P Q (shapeSlot s) U V) (i : I)
    (positive : 0 < (s i).val) (unit : (Fintype.card (Rest (ShapeLetter s) i) : K) ≠ 0) :
    SlotLift (Q i) (ShapeLetter s i) where
  U := stack U V * slotEmbedding i
  V := slotReadback i * stack V U
  project := by
    rw [h.slots i,shapeSlot,ite_eq_right (Nat.ne_of_gt positive),canonicalSlot]
    simp only [Matrix.mul_assoc]
  inverse := by
    have middle : stack V U * stack U V = 1 := by rw [stack_mul,h.inverse,stack_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (stack V U) (stack U V),middle,Matrix.one_mul,
      slotReadback,Matrix.smul_mul,slotEmbedding_gram,smul_smul,inv_mul_cancel₀ unit,one_smul]

variable {Y : Type} {enc : Y → Oracle.Word} {L : Y → Type} [∀ y,Field (L y)]
  {e : Index L} {P₀ : ∀ y,Matrix D D (L y)}
  {Q₀ : ∀ y,I → Matrix (D × D) (D × D) (L y)}
  {U₀ : ∀ y,Matrix D (ShapeWord s) (L y)} {V₀ : ∀ y,Matrix (ShapeWord s) D (L y)}

theorem Fits.routeShapeSlot_read (h : ∀ y,Fits (P₀ y) (Q₀ y) (shapeSlot s) (U₀ y) (V₀ y))
    (ops : e.RingOps false (fun _ => True) enc) (u : MatRead enc e U₀) (v : MatRead enc e V₀)
    (i : I) (positive : 0 < (s i).val)
    (unit : ∀ y,(Fintype.card (Rest (ShapeLetter s) i) : L y) ≠ 0) :
    MatRead enc e (fun y => ((h y).routeShapeSlot i positive (unit y)).U) ∧
      MatRead enc e (fun y => ((h y).routeShapeSlot i positive (unit y)).V) := by
  have fst : MatRead enc e (fun y => stack (U₀ y) (V₀ y)) := fun x y => ops.mul (u x.1 y.1) (v y.2 x.2)
  have snd : MatRead enc e (fun y => stack (V₀ y) (U₀ y)) := fun x y => ops.mul (v x.1 y.1) (u y.2 x.2)
  exact ⟨MatRead.mul ops fst (slot_embedding_read (A:=ShapeLetter s) ops i),
    MatRead.mul ops (slot_readback_read (A:=ShapeLetter s) ops i) snd⟩

end Holant.Oracle.Chart.JointFrame
