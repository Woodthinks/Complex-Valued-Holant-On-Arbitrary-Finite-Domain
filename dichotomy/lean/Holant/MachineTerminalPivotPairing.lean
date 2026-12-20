import Holant.MachineTerminalPivotDual
import Holant.ScalarBookNormMenu

/-! The whole-table pairing protects each normalized pure-pair
pairing through the same integral pivot. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Rigid.Pieces
open Matrix Finset
open scoped Classical

variable {K J R : Type} [Field K] [Fintype R] [Fintype J] [DecidableEq J]
  {X Y : J → Type} [∀ j,Fintype (X j)] [∀ j,Fintype (Y j)]
  (g h : R → K) (P Q : Matrices K X Y)

/-- `g`, `P` are the normalized primal factors; `h`, `Q` are the
independently lifted conjugate factors. -/
theorem pivot_product_pairing :
    (∑ r : R, ∑ a : ∀ j,X j × Y j,
      (h r * ∏ j,Q j (a j).2 (a j).1) *
        (g r * ∏ j,P j (a j).2 (a j).1)) =
    (∑ r,h r * g r) * ∏ j,∑ a : X j × Y j,Q j a.2 a.1 * P j a.2 a.1 := by
  have separate (r : R) (a : ∀ j,X j × Y j) :
      (h r * ∏ j,Q j (a j).2 (a j).1) *
          (g r * ∏ j,P j (a j).2 (a j).1) =
        (h r * g r) * ∏ j,Q j (a j).2 (a j).1 * P j (a j).2 (a j).1 := by
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [separate,← Finset.mul_sum]
  rw [Fintype.prod_sum]
  rw [← Finset.sum_mul]

theorem pivot_pairing_factor_ne_zero
    (live : (∑ r : R, ∑ a : ∀ j,X j × Y j,
      (h r * ∏ j,Q j (a j).2 (a j).1) *
        (g r * ∏ j,P j (a j).2 (a j).1)) ≠ 0) (j : J) :
    (∑ a : X j × Y j,Q j a.2 a.1 * P j a.2 a.1) ≠ 0 := by
  rw [pivot_product_pairing] at live
  exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul live)) j (Finset.mem_univ j)

end Holant.Channel.Filtration.Rigid.Pieces
