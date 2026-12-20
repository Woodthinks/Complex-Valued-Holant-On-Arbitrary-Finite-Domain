import Holant.MachineRouteNormalizePair

/-! Any invertible proportional book slice, whether registered or
unregistered, can use the same bounded determinant menu. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Pauli Slot.Toral PhaseFlow.Palette
open Pauli.Sites.Selection.Plan.Viewed (protect)
open scoped Classical ComplexOrder

variable {X Y k : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Field k] {L : Set ℂ} {d : ℕ}
  (π : Descent.Place k) (M : Matrix X Y ℂ)

/-- Determinant normalization depends only on the finite table entries,
so it does not require the pair to be outside the retained register. -/
theorem normalize_proportional_slice (dim : Fintype.card X = Fintype.card Y)
    (bound : Fintype.card X ≤ d) (listed : ∀ i j,M i j ∈ L) (proportional : Proportional M)
    (avoid : π.Avoids (protect (detNormalized L d))) :
    ∃ (c : ℂ) (U : Matrix X Y ℂ) (P : Matrix X Y k) (Q : Matrix Y X k),
      c ≠ 0 ∧ U = c • M ∧ Along π U P ∧ Along π Uᴴ Q ∧ P * Q = 1 ∧ Q * P = 1 ∧
      ∀ i j,U i j ≠ 0 → P i j ≠ 0 := by
  obtain ⟨c,U,P,Q,hc,shape,_,lift⟩ :=
    normalized_proportional_pair_lifts π M dim bound listed proportional avoid
  exact ⟨c,U,P,Q,hc,shape,lift⟩

end Holant.Oracle.Chart.Transfer
