import Holant.MachineRouteProtectedDensity
import Holant.ResidueTerminalBookNorm

/-! Flattening two actual slots preserves the complete primal-dual
pairing as the trace of the resulting density matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli.Change
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  (i j : I) (different : i ≠ j) (align : D i ≃ D j)

def flattenPairDual (g : Config D → K) : Matrix (PairRest (D := D) i j) (D i × D i) K :=
  fun rest row => g ((pairWord (D := D) i j different).symm ((row.1,align row.2),rest))

theorem flattenPair_trace_pairing (f g : Config D → K) :
    (Matrix.of (flattenPair i j different (f := fun _ : Unit => f) align ()) *
      flattenPairDual i j different align g).trace = ∑ z,f z * g z := by
  let e : (D i × D i) × PairRest (D := D) i j ≃ Config D :=
    (((Equiv.refl (D i)).prodCongr align).prodCongr (Equiv.refl _)).trans
      (pairWord (D := D) i j different).symm
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply,
    flattenPair,flattenPairDual]
  have same := e.sum_comp (fun z => f z * g z)
  rw [Fintype.sum_prod_type] at same
  exact same

end Holant.Oracle.Chart.Weyl
