import Holant.MachineTerminalRankTransport
import Holant.MachineScanGauge

/-! Paired changes of basis and injective field maps preserve the ranks
used to number the slots of a terminal sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart
open Matrix

variable {X Y K L : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Field K] [Field L]

theorem rank_paired_conjugate (P : Matrix X X K) (U : Matrix Y X K) (V : Matrix X Y K)
    (_uv : U * V = 1) (vu : V * U = 1) : (U * P * V).rank = P.rank := by
  apply corner_rank (U * P * V) P U V
  · simp only [Matrix.mul_assoc,vu,Matrix.mul_one]
    rw [← Matrix.mul_assoc,vu,Matrix.one_mul]
  · rfl

end Holant.Oracle.Chart

namespace Holant.Oracle.Chart.Transfer.BasisMap
open Matrix

variable {X Y K : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Field K]

theorem push_rank (a : BasisMap X Y K) (P : Matrix X X K) : (a.push P).rank = P.rank :=
  rank_paired_conjugate P a.u a.v a.uv a.vu

end Holant.Oracle.Chart.Transfer.BasisMap
