import Holant.ClassicalRouteFieldComparison
import Holant.MachineScanSignal
import Holant.ClassicalRouteLocalReduction

/-! Pure and product visits lift through the same integral table.
The product branch inverts only the nonzero residue trace of its
finish projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition

variable {X L : Type} [Fintype X] [Field L] {v : Descent.Place L}
  {M N P Q : Matrix X X ℂ} {M' N' P' Q' : Matrix X X L}

omit [Fintype X] in
theorem Along.transfer_conjugation (hM : Along v M M') (hN : Along v N N') :
    Along v (C M N) (C M' N') := by
  obtain ⟨A,rfl,rfl⟩ := hM
  obtain ⟨B,rfl,rfl⟩ := hN
  let T : MapOn X v.A := Matrix.of fun i j => A i.1 j.1 * B j.2 i.2
  refine ⟨T,?_,?_⟩ <;> ext i j <;>
    simp only [T,Matrix.map_apply,Matrix.of_apply,ClassicalSum.Cycle.conjugation,map_mul]

theorem Along.transfer_reset (hP : Along v P P') (hQ : Along v Q Q')
    (hq : Q'.trace ≠ 0) : Along v (Z P Q) (Z P' Q') := by
  obtain ⟨a,ha,hρ⟩ := hQ.trace_pair.inv hq
  obtain ⟨A,rfl,rfl⟩ := hP
  obtain ⟨B,rfl,rfl⟩ := hQ
  let T : MapOn X v.A := Matrix.of fun i j => A i.1 i.2 * B j.2 j.1 * a
  refine ⟨T,?_,?_⟩
  · ext i j
    simp only [T,Matrix.map_apply,Matrix.of_apply,Z,map_mul,ha]
  · ext i j
    simp only [T,Matrix.map_apply,Matrix.of_apply,Z,map_mul,hρ]

end Holant.Oracle.Chart.Transfer
