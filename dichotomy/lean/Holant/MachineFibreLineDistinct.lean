import Holant.ClassicalRouteChartFrame
import Holant.MachineScanSignal

/-! Trace-one orthogonal projectors remain distinguishable after a
simultaneous change of frames and specialization. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
namespace Holant.Oracle.Chart.Transfer.ChartFrame
open Matrix Channel Channel.Filtration Descent
open scoped Classical

variable {D K L : Type} [Fintype D] [DecidableEq D] [Field K] [Field L]
  {a : ChartFrame D D L} {ν : Place L} {j : K →+* L}

theorem HoldsMatrixSector.separate {E F : Channel.Op (D × D)} {Q : Matrix (D × D) (D × D) K}
    (h : a.HoldsMatrixSector ν j E Q) (g : a.HoldsMatrixSector ν j F Q)
    (idem : E * E = E) (orth : E * F = 0) (one : E.trace = 1) : False := by
  have live := h.mul h
  have dead := h.mul g
  rw [idem] at live
  rw [orth] at dead
  obtain ⟨A,left,readA⟩ := live
  obtain ⟨B,right,readB⟩ := dead
  have eq : A = B := (a.numeric.pair a.numeric.dual).push_injective (readA.symm.trans readB)
  have aTrace := left.trace_pair
  have bTrace := right.trace_pair
  rw [ReplayOp.View.trace,one] at aTrace
  rw [ReplayOp.View.trace,Matrix.trace_zero,← eq] at bTrace
  have u : A.trace = 1 := by simpa using Scalar.number (n:=1) (by simpa using aTrace :
    Scalar ν ((1 : ℕ) : ℂ) A.trace)
  have v : A.trace = 0 := by simpa using Scalar.number (n:=0) (by simpa using bTrace :
    Scalar ν ((0 : ℕ) : ℂ) A.trace)
  exact one_ne_zero (u.symm.trans v)

end Holant.Oracle.Chart.Transfer.ChartFrame
