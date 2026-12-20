import Holant.ClassicalRouteSpinComparison
import Holant.MachineTerminalSlotUnitExtension
import Holant.MachineRouteBridgeGauge

/-! Absorb a same-place local diagonal unit into the numerical side
of a physical route spin frame. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Pauli.Route
open Matrix Oracle.Transfer
open scoped Classical

variable {D K : Type} [Fintype D] [DecidableEq D] [Field K]

/-- A diagonal unit is a reciprocal coordinate frame. -/
def Coordinates.diagonalUnits (u : D → Kˣ) : Coordinates D K where
  U := Matrix.diagonal (fun x => (u x : K))
  V := Matrix.diagonal (fun x => ((u x)⁻¹ : Kˣ))
  uv := (diagonal_units_inverse u).2
  vu := (diagonal_units_inverse u).1

/-- Apply one reciprocal frame after another. -/
def Coordinates.compose (a b : Coordinates D K) : Coordinates D K where
  U := a.U * b.U
  V := b.V * a.V
  uv := by
    calc
      _ = a.U * (b.U * b.V) * a.V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [b.uv,Matrix.mul_one,a.uv]
  vu := by
    calc
      _ = b.V * (a.V * a.U) * b.U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [a.vu,Matrix.mul_one,b.vu]

/-- The complex frame is retained; only the numeric frame is adjusted. -/
def SpinFrame.withDiagonalUnits (a : SpinFrame D K) (u : D → Kˣ) : SpinFrame D K :=
  (a.1,(Coordinates.diagonalUnits u).compose a.2)

theorem SpinFrame.withDiagonalUnits_U (a : SpinFrame D K) (u : D → Kˣ) :
    (a.withDiagonalUnits u).2.U = Matrix.diagonal (fun x => (u x : K)) * a.2.U := rfl

theorem SpinFrame.withDiagonalUnits_V (a : SpinFrame D K) (u : D → Kˣ) :
    (a.withDiagonalUnits u).2.V = a.2.V * Matrix.diagonal (fun x => (((u x)⁻¹ : Kˣ) : K)) := rfl

end Holant.Pauli.Route
