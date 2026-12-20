import Holant.MachineTerminalShapeSlotGauge
import Holant.MachineRouteSlotOrientation
import Holant.MachineRouteSlotRetype

/-! Reversing a route incidence changes the same slot gauge by the
inverse-transpose rule used by its native ket coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

variable {D A K : Type} [Fintype D] [Fintype A] [Field K]
  {P : Matrix D D K} (physical searched : SlotLift P A)
  (X Z : Matrix A A K)
  (first : searched.U = physical.U * stack Z X)
  (second : searched.V = stack X Z * physical.V)

include first second in
theorem oriented_slot_gauge (side : Bool) :
    let H := if side then Zᵀ else X
    let H' := if side then Xᵀ else Z
    ((searched.oriented side).U = (physical.oriented side).U * stack H' H) ∧
      ((searched.oriented side).V = stack H H' * (physical.oriented side).V) := by
  cases side
  · simpa [oriented] using And.intro first second
  · constructor
    · change searched.Vᵀ = physical.Vᵀ * stack Xᵀ Zᵀ
      rw [second,Matrix.transpose_mul]
      congr 1
    · change searched.Uᵀ = stack Zᵀ Xᵀ * physical.Uᵀ
      rw [first,Matrix.transpose_mul]
      congr 1

variable {B : Type} [Fintype B] (letter : B ≃ A)

include first second in
theorem retyped_slot_gauge :
    let H := X.submatrix letter letter
    let H' := Z.submatrix letter letter
    ((searched.retype letter).U = (physical.retype letter).U * stack H' H) ∧
      ((searched.retype letter).V = stack H H' * (physical.retype letter).V) := by
  constructor
  · change searched.U.submatrix id (letter.prodCongr letter) = _
    rw [first]
    have h : (stack Z X).submatrix (letter.prodCongr letter) (letter.prodCongr letter) =
        stack (Z.submatrix letter letter) (X.submatrix letter letter) := by
      ext ⟨a,b⟩ ⟨c,d⟩
      rfl
    rw [← h]
    exact (Matrix.submatrix_mul_equiv _ _ (Equiv.refl D) (letter.prodCongr letter)
      (letter.prodCongr letter)).symm
  · change searched.V.submatrix (letter.prodCongr letter) id = _
    rw [second]
    have h : (stack X Z).submatrix (letter.prodCongr letter) (letter.prodCongr letter) =
        stack (X.submatrix letter letter) (Z.submatrix letter letter) := by
      ext ⟨a,b⟩ ⟨c,d⟩
      rfl
    rw [← h]
    exact (Matrix.submatrix_mul_equiv _ _ (letter.prodCongr letter) (letter.prodCongr letter)
      (Equiv.refl D)).symm

/-- Reconstruct the physical-letter lift from a searched lift and its
reciprocal coefficient gauge. -/
def gaugePullback (s : SlotLift P A) (H H' : Matrix A A K)
    (forward : H * H' = 1) (backward : H' * H = 1) : SlotLift P A where
  U := s.U * stack H H'
  V := stack H' H * s.V
  project := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (stack H H') (stack H' H),stack_mul,forward,stack_one,Matrix.one_mul,s.project]
  inverse := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc s.V s.U,s.inverse,Matrix.one_mul]
    simp only [stack_mul,backward,stack_one]

theorem gaugePullback_slot (s : SlotLift P A) (H H' : Matrix A A K)
    (forward : H * H' = 1) (backward : H' * H = 1) :
    let t := s.gaugePullback H H' forward backward
    s.U = t.U * stack H' H ∧ s.V = stack H H' * t.V := by
  constructor
  · dsimp [gaugePullback]
    rw [Matrix.mul_assoc]
    simp only [stack_mul,forward,stack_one,Matrix.mul_one]
  · dsimp [gaugePullback]
    rw [← Matrix.mul_assoc]
    simp only [stack_mul,forward,stack_one,Matrix.one_mul]

end Holant.Oracle.Transfer.SlotLift
