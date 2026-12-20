import Holant.ClassicalRouteSlotSpinUnit

/-! A reciprocal unit on a matrix wire changes to its reciprocal on
the oppositely oriented wire. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Route
open Matrix Oracle.Transfer Oracle.Chart.JointFrame
open scoped Classical Kronecker

variable {D K : Type} [Fintype D] [DecidableEq D] [Field K]

def Coordinates.dual (a : Coordinates D K) : Coordinates D K where
  U := a.Vᵀ
  V := a.Uᵀ
  uv := by rw [← Matrix.transpose_mul,a.uv,Matrix.transpose_one]
  vu := by rw [← Matrix.transpose_mul,a.vu,Matrix.transpose_one]

def SpinFrame.dual (a : SpinFrame D K) : SpinFrame D K := (a.1.dual,a.2.dual)

theorem Coordinates.dual_compose_U (a b : Coordinates D K) :
    (a.compose b).dual.U = (a.dual.compose b.dual).U := by
  simp [Coordinates.dual,Coordinates.compose,Matrix.transpose_mul]

theorem Coordinates.dual_compose_V (a b : Coordinates D K) :
    (a.compose b).dual.V = (a.dual.compose b.dual).V := by
  simp [Coordinates.dual,Coordinates.compose,Matrix.transpose_mul]

theorem Coordinates.dual_diagonal_U (u : D → Kˣ) :
    (Coordinates.diagonalUnits u).dual.U =
      (Coordinates.diagonalUnits (fun x => (u x)⁻¹)).U := by
  simp [Coordinates.dual,Coordinates.diagonalUnits]

theorem Coordinates.dual_diagonal_V (u : D → Kˣ) :
    (Coordinates.diagonalUnits u).dual.V =
      (Coordinates.diagonalUnits (fun x => (u x)⁻¹)).V := by
  simp [Coordinates.dual,Coordinates.diagonalUnits]

/-- A diagonal correction on one end induces its reciprocal correction
after reversing the frame. -/
theorem SpinFrame.dual_diagonal_U (a : SpinFrame D K) (u : D → Kˣ) :
    (a.withDiagonalUnits u).dual.2.U =
      (a.dual.withDiagonalUnits (fun x => (u x)⁻¹)).2.U := by
  simp [SpinFrame.dual,SpinFrame.withDiagonalUnits,Coordinates.dual,
    Coordinates.compose,Coordinates.diagonalUnits,Matrix.transpose_mul]

theorem SpinFrame.dual_diagonal_V (a : SpinFrame D K) (u : D → Kˣ) :
    (a.withDiagonalUnits u).dual.2.V =
      (a.dual.withDiagonalUnits (fun x => (u x)⁻¹)).2.V := by
  simp [SpinFrame.dual,SpinFrame.withDiagonalUnits,Coordinates.dual,
    Coordinates.compose,Coordinates.diagonalUnits,Matrix.transpose_mul]

omit [Fintype D] [DecidableEq D] in
/-- Swapping the two matrix indices exchanges forward and reciprocal
slot gauges, with the transposes required by the opposite incidence. -/
theorem stack_peer_swap (F G : Matrix D D K) :
    (stack F G).submatrix (Equiv.prodComm D D) (Equiv.prodComm D D) = stack Gᵀ Fᵀ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [stack,Matrix.transpose_apply,mul_comm]

end Holant.Pauli.Route
