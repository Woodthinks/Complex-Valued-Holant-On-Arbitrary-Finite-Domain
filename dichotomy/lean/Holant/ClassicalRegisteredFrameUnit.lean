import Holant.ClassicalRouteChartFrame
import Holant.ClassicalRouteSlotSpinUnit
import Holant.ClassicalRoutePrimalLifts

/-! Changing the spin by a diagonal unit that stabilizes the slot
projector leaves its numbered comparison intact. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
noncomputable section

namespace Holant.Pauli.Route
open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {D K : Type} [Fintype D] [DecidableEq D] [Field K]

theorem Coordinates.compose_reframe (g h : Coordinates D K) (R : MapOn D K) :
    (g.compose h).reframe (g.compose h) R = g.reframe g (h.reframe h R) := by
  simp only [reframe,direct,inverse,compose,← C_mul_C,Matrix.mul_assoc]

end Holant.Pauli.Route

namespace Holant.Oracle.Chart.Transfer.ChartFrame
open Matrix Pauli.Route ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {D K L : Type} [Fintype D] [DecidableEq D] [Field K] [Field L]
  {ν : Descent.Place L} {j : K →+* L} {a : ChartFrame D D L}

theorem HoldsMatrixSector.native_numbered_along
    {Q : MapOn D ℂ} {R : MapOn D K} {B : MapOn D L}
    (h : a.HoldsMatrixSector ν j Q R)
    (read : Along ν (a.complexSpin.reframe a.complexSpin Q) B)
    (u : D → Lˣ)
    (fix : (Coordinates.diagonalUnits u).reframe (Coordinates.diagonalUnits u) B = B)
    {d : ℕ} (e : Fin d ≃ D × D) :
    let frame := a.routeSpin.withDiagonalUnits u
    let c := numberedGauge e frame.1
    let f := numberedGauge e frame.2
    Along ν (c.U * Q.submatrix e e * c.V)
      (f.U * (R.submatrix e e).map j * f.V) := by
  obtain ⟨T,hT,eq⟩ := h
  rw [← a.complexSpin_reframe] at hT
  rw [← a.fieldSpin_reframe,read.functional hT |>.symm] at eq
  let frame := a.routeSpin.withDiagonalUnits u
  have numeric : frame.2.reframe frame.2 (R.map j) = B := by
    change ((Coordinates.diagonalUnits u).compose a.fieldSpin.inverseFrame).reframe
      ((Coordinates.diagonalUnits u).compose a.fieldSpin.inverseFrame) _ = B
    rw [Coordinates.compose_reframe,eq,Coordinates.undo_reframe,fix]
  change Along ν
    (a.complexSpin.direct.submatrix e e * Q.submatrix e e * a.complexSpin.inverse.submatrix e e)
    (frame.2.direct.submatrix e e * (R.map j).submatrix e e * frame.2.inverse.submatrix e e)
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  change Along ν ((a.complexSpin.reframe a.complexSpin Q).submatrix e e)
    ((frame.2.reframe frame.2 (R.map j)).submatrix e e)
  rw [numeric]
  exact read.submatrix e e

end Holant.Oracle.Chart.Transfer.ChartFrame
