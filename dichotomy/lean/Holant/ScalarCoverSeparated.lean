import Holant.ScalarTypedCycles
import Holant.ScalarCoverPartition
import Holant.ScalarSeparatedUnits

/-! Separating the assignments on retained and pure wires factors the
contraction into the registered contraction and the actual pure-cycle traces. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.ClassicalSum.Block
open Matrix Quadratic.Mixed Oracle.Tour
open scoped Classical

variable {E L K : Type} [Fintype E] [DecidableEq E] [Field K] {D : E → Type}
  [∀ e, Fintype (D e)] {d b : ℕ} (Γ : Frame L K d b)
  (retained : E → Prop) [DecidablePred retained]

theorem separated_contraction {n : ℕ} (π : Equiv.Perm (Fin n)) {X : Fin n → Type}
    [∀ i, Fintype (X i)] (dim : ∀ i, Fintype.card (X i) = Fintype.card (X (π i)))
    (M : ∀ i, Matrix (X i) (X (π i)) K)
    (a : retainedAssignments (D := D) retained ≃ (∀ i, Γ.D i))
    (b₀ : pureAssignments (D := D) retained ≃ (∀ i, X i))
    (c : K) (hc : c ≠ 0) (v : (∀ e, D e) → K)
    (hv : ∀ x, v x = c * (∏ i, Γ.ket i (Quadratic.Mixed.read Γ.p (a (fun e => x e.val)) i)) *
      ∏ i, M i (b₀ (fun e => x e.val) i) (b₀ (fun e => x e.val) (π i))) :
    (∑ x, v x) =
      contraction (some ⟨Γ,c,hc,List.ofFn (typedWalk π dim M)⟩) := by
  rw [split_assignment_sum retained v (fun y => ∏ i, Γ.ket i (Quadratic.Mixed.read Γ.p (a y) i))
    (fun z => ∏ i, M i (b₀ z i) (b₀ z (π i))) c hv]
  have ha := a.sum_comp (fun y => ∏ i, Γ.ket i (Quadratic.Mixed.read Γ.p y i))
  have hb := b₀.sum_comp (fun z => ∏ i, M i (z i) (z (π i)))
  rw [ha,hb,typed_trace_formula π dim M,contraction,Cycle.Walk.product_correct]
  rfl

end Holant.ClassicalSum.Block
