import Holant.MachineFibreAxisStep
import Holant.MachineFibreMatrixPadding
import Holant.MachineRouteCarrierTrace

/-! The return at a registered cycle can be tested with the padded
matrices of its physical register. The choice of a coordinate on an
intermediate wire cancels between its incoming and outgoing visits. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Transfer.AxisFrame
open Matrix Oracle.Chart.Transfer ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Channel.Filtration.Controlled RegisteredCycle
open scoped Classical

variable {D K Z : Type} [Fintype D] [Field K] [Fintype Z] [DecidableEq Z] {n : ℕ}
  {A : Fin (n+1) → Type} [∀ i,Fintype (A i)]

theorem registered_cycle
    (w : ∀ i,AxisFrame D (A i) K)
    (P : Fin (n+1) → Matrix (D × D) (D × D) K) (T : Fin (n+1) → MapOn (D × D) K)
    (M : ∀ i,Matrix (A i) (A (finRotate _ i)) K) (l : ∀ i,A i ↪ Z)
    (step : ∀ i,(w i).Step (w (finRotate _ i)) (P i) (P (finRotate _ i)) (T i) (M i))
    (nonzero : (List.ofFn fun i => padPair (l i) (l (finRotate _ i)) (M i)).prod.trace ≠ 0) :
    partialTrace (regroupMap (Y (P 0) * (List.ofFn T).prod)) ≠ 0 := by
  unfold Step at step
  choose s t N su sv tu tv law mn nm visit using step
  let next := finRotate (n+1)
  have size (i : Fin (n+1)) : Fintype.card (A 0) = Fintype.card (A i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have eq := Oracle.Chart.rank_of_paired_frame (mn i.castSucc) (nm i.castSucc)
      have turn : finRotate _ i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [Matrix.rank_one,turn] at eq
      exact ih.trans eq
  let r (i : Fin (n+1)) : A 0 ≃ A i := Fintype.equivOfCardEq (size i)
  let chart (i : Fin (n+1)) := (s i).retype (r i)
  let F (i : Fin (n+1)) := (M i).submatrix (r i) (r (next i))
  let R (i : Fin (n+1)) := (N i).submatrix (r (next i)) (r i)
  have forward (i : Fin (n+1)) : F i * R i = 1 := by
    unfold F R
    rw [Matrix.submatrix_mul_equiv,mn,Matrix.submatrix_one_equiv]
  have reverse (i : Fin (n+1)) : R i * F i = 1 := by
    unfold F R
    rw [Matrix.submatrix_mul_equiv,nm,Matrix.submatrix_one_equiv]
  have boxes (i : Fin (n+1)) : T i =
      C ((chart i).bridge (chart (next i)) (F i) (R i))
        ((chart (next i)).bridge (chart i) (R i) (F i)) := by
    unfold chart F R
    rw [SlotLift.retype_bridge,SlotLift.retype_bridge,visit]
    unfold SlotLift.bridge
    rw [tu,tv,su (next i),sv (next i)]
  let u (i : Fin (n+1)) := inc K ((r i).toEmbedding.trans (l i))
  let v (i : Fin (n+1)) := (u i)ᵀ
  let entries (i : Fin (n+1)) := padPair (l i) (l (next i)) (M i)
  have left (i : Fin (n+1)) : v i * u i * F i = F i := by
    unfold v u
    rw [inc_left,Matrix.one_mul]
  have weighted (i : Fin (n+1)) : ∃ c : K,c ≠ 0 ∧ entries i = c • (u i * F i * v (next i)) := by
    refine ⟨1,one_ne_zero,?_⟩
    unfold entries v u F
    rw [one_smul,← padPair_inc,padPair_retype]
  have native := (projective_framed_cycle_nonzero F u v entries left weighted).mp nonzero
  have physical := SlotLift.trace_of_cycle P chart ((law 0).retype (r 0)) F R forward reverse
  rw [funext boxes]
  exact physical.mpr native

end Holant.Oracle.Transfer.AxisFrame
