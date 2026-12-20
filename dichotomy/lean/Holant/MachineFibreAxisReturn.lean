import Holant.MachineFibreAxisCycle
import Holant.MachineFibreCyclicRouting

/-! A registered walk uses the same computed return box as every other
trial. The support proof can therefore take place over the residue
field of the physical sector. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Transfer.ActualVisits
open Matrix Tour ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Oracle.Chart.Transfer Pauli.Route RegisteredCycle
open scoped Classical

variable {X I L Ω D Z : Type} [Field L] [Field Ω] [Fintype D] [Fintype Z] [DecidableEq Z]
  {m n t r : ℕ} {T : Local X I n t r L} {G : Guide n t} {x : X}
  {A : ActualVisits T G x} {P : Pairing m} {e : Fin m ↪o Fin n}

include P e in
theorem CyclicRouting.registered_return (H : A.CyclicRouting P e)
    (num : Fin r ≃ D × D) (j : L →+* Ω) (p : Tour.Path n)
    {Y : Fin (p.steps+1) → Type} [∀ i,Fintype (Y i)]
    (w : ∀ i,AxisFrame D (Y i) Ω)
    (M : ∀ i,Matrix (Y i) (Y (finRotate _ i)) Ω) (l : ∀ i,Y i ↪ Z)
    (step : ∀ i,
      let s := p.position i
      let u := p.position (finRotate _ i)
      (w i).Step (w (finRotate _ i))
        (((A.sector s).submatrix num.symm num.symm).map j)
        (((A.sector u).submatrix num.symm num.symm).map j)
        ((unnumberTransfer num (A.transfer s u)).map j) (M i))
    (nonzero : (List.ofFn fun i => padPair (l i) (l (finRotate _ i)) (M i)).prod.trace ≠ 0) :
    partialTrace ((A.returnBox p).submatrix (numberedRegroup num) (numberedRegroup num)) ≠ 0 := by
  let R := H.native (RingHom.id L) (fun _ => (1 : Matrix (Fin 1) (Fin 1) L)) (by simp)
  have read := R.return_test_overfield num j p
  rw [R.mapped_return] at read
  exact read.mp (AxisFrame.registered_cycle w
    (fun i => ((A.sector (p.position i)).submatrix num.symm num.symm).map j)
    (fun i => (unnumberTransfer num
      (A.transfer (p.position i) (p.position (finRotate _ i)))).map j) M l step nonzero)

end Holant.Oracle.Transfer.ActualVisits
