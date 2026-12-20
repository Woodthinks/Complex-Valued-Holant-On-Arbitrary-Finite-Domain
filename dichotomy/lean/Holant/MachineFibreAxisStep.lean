import Holant.MachineFibreAxisFrame
import Holant.ClassicalRouteSpinComparison

/-! Local bridge equations are independent of the temporary alphabet
used to invert a square column. This form composes along a path whose
successive wire carriers need not be definitionally equal. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Transfer.AxisFrame
open Matrix Oracle.Chart.Transfer ClassicalSum.Cycle ClassicalSum.Cycle.Transition Pauli.Route
open scoped Classical

variable {D K A B Y X Z : Type} [Fintype D] [Field K] [Fintype A] [Fintype B]
    [Fintype Y] [Fintype X] [Fintype Z]

def Step (w : AxisFrame D A K) (v : AxisFrame D B K)
    (P Q : Matrix (D × D) (D × D) K) (T : MapOn (D × D) K) (M : Matrix A B K) : Prop :=
  ∃ (s : SlotLift P A) (t : SlotLift Q B) (N : Matrix B A K),
    s.U = w.U ∧ s.V = w.V ∧ t.U = v.U ∧ t.V = v.V ∧ s.TraceLaw ∧
    M * N = 1 ∧ N * M = 1 ∧ T = C (s.bridge t M N) (t.bridge s N M)

theorem bridge_outer {P Q : Matrix X X K} (s : SlotLift P A) (t : SlotLift Q B)
    (e : Z ≃ X) (M : Matrix A B K) (N : Matrix B A K) :
    (s.reindex e).bridge (t.reindex e) M N = (s.bridge t M N).submatrix e e := by
  ext i j
  rfl

theorem step_of_key {n : ℕ} (num : Fin n ≃ D × D)
    (w : AxisFrame D A K) (v : AxisFrame D B K)
    {P Q : Matrix (Fin n) (Fin n) K} (s : SlotLift P Y) (t : SlotLift Q Y)
    (f : Y ≃ A) (g : Y ≃ B) (source : w.Matches num f s) (target : v.Matches num g t)
    (law : (s.reindex num.symm).TraceLaw)
    (M N : Matrix Y Y K) (mn : M * N = 1) (nm : N * M = 1)
    (T : MapOn (Fin n) K) (key : T = C (s.bridge t M N) (t.bridge s N M)) :
    w.Step v (P.submatrix num.symm num.symm) (Q.submatrix num.symm num.symm)
      (unnumberTransfer num T) (M.submatrix f.symm g.symm) := by
  let a := (s.reindex num.symm).retype f.symm
  let b := (t.reindex num.symm).retype g.symm
  have su := w.matrices source
  have tv := v.matrices target
  refine ⟨a,b,N.submatrix g.symm f.symm,su.1,su.2,tv.1,tv.2,law.retype f.symm,?_,?_,?_⟩
  · rw [Matrix.submatrix_mul_equiv,mn,Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv,nm,Matrix.submatrix_one_equiv]
  · unfold a b
    rw [SlotLift.retype_bridge,SlotLift.retype_bridge,bridge_outer,bridge_outer,key]
    rfl

end Holant.Oracle.Transfer.AxisFrame
