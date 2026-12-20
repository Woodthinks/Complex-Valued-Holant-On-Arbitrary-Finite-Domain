import Holant.MachineTerminalPackets
import Holant.MachineTerminalJointGaugeAction

/-! A packet carried by the physical slot is pulled through the same
change of coordinates as the coefficient tensor. Reversing the wire
interchanges both matrix coordinates and the two transpose gauges. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix JointFrame
open scoped Classical

variable {X Y D k : Type} [Field k]

def orientLabel (side : Bool) (P : Relay.Label X k) : Relay.Label X k :=
  if side then P.submatrix Prod.swap Prod.swap else P

omit [Field k] in
theorem orientLabel_twice (side : Bool) (P : Relay.Label X k) :
    orientLabel side (orientLabel side P) = P := by
  cases side <;> rfl

omit [Field k] in
theorem orientLabel_submatrix (side : Bool) (P : Relay.Label X k) (u : Y ≃ X) :
    orientLabel side (P.submatrix (u.prodCongr u) (u.prodCongr u)) =
      (orientLabel side P).submatrix (u.prodCongr u) (u.prodCongr u) := by
  cases side <;> rfl

theorem orientLabel_stack (side : Bool) (H L : Matrix X X k) :
    orientLabel side (stack (if side then Lᵀ else H) (if side then Hᵀ else L)) =
      stack H L := by
  cases side
  · rfl
  · ext ⟨a,b⟩ ⟨c,d⟩
    exact mul_comm _ _

theorem orientLabel_mul [Fintype X] (side : Bool) (P Q : Relay.Label X k) :
    orientLabel side (P * Q) = orientLabel side P * orientLabel side Q := by
  cases side
  · rfl
  · exact (Matrix.submatrix_mul_equiv P Q (Equiv.prodComm X X)
      (Equiv.prodComm X X) (Equiv.prodComm X X)).symm

theorem stack_submatrix (H L : Matrix X X k) (u v : Y ≃ X) :
    stack (H.submatrix u v) (L.submatrix v u) =
      (stack H L).submatrix (u.prodCongr u) (v.prodCongr v) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rfl

theorem slotPacket_move [Fintype X] [DecidableEq X] [Fintype D] [Fintype Y]
    (side : Bool) (old new : X ≃ Y) (H L : Matrix X X k)
    (U A : Matrix (D × D) (X × X) k) (V B : Matrix (X × X) (D × D) k)
    (vu : V * U = 1)
    (forward : A = U * stack (if side then Hᵀ else L) (if side then Lᵀ else H))
    (backward : B = stack (if side then Lᵀ else H) (if side then Hᵀ else L) * V)
    (Q : Relay.Label X k) (R : Relay.Label Y k)
    (read : R.submatrix (new.prodCongr new) (new.prodCongr new) =
      B * (U * orientLabel side Q * V) * A) :
    orientLabel side R =
      stack (H.submatrix new.symm old.symm) (L.submatrix old.symm new.symm) *
        Q.submatrix (old.symm.prodCongr old.symm) (old.symm.prodCongr old.symm) *
      stack (L.submatrix old.symm new.symm) (H.submatrix new.symm old.symm) := by
  have core : R.submatrix (new.prodCongr new) (new.prodCongr new) =
      stack (if side then Lᵀ else H) (if side then Hᵀ else L) * orientLabel side Q *
        stack (if side then Hᵀ else L) (if side then Lᵀ else H) := by
    rw [read,forward,backward]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V U,vu,Matrix.one_mul,← Matrix.mul_assoc V U,vu,Matrix.one_mul]
  have oriented := congrArg (orientLabel side) core
  rw [orientLabel_submatrix,orientLabel_mul,orientLabel_mul,orientLabel_twice,
    orientLabel_stack,orientLabel_stack] at oriented
  rw [stack_submatrix,stack_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,← oriented]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.submatrix_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.apply_symm_apply]

end Holant.Oracle.Chart.Weyl
