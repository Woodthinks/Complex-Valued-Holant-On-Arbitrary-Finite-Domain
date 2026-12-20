import Holant.MachineRouteIdentityDensity

/-! Independent invertible row and spectator changes preserve the
non-one-line consequence of an identity density. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Transfer
open Matrix
open scoped Classical

variable {A B K : Type} [Fintype A] [DecidableEq A] [Fintype B] [Field K]
  (F : Matrix A B K) (G : Matrix B A K)
  (L L' : Matrix A A K) (R R' : Matrix B B K) (c : K)

theorem identity_density_gauge (left : L * L' = 1) (right : R * R' = 1)
    (density : F * G = c • (1 : Matrix A A K)) :
    (L * F * R) * (R' * G * L') = c • (1 : Matrix A A K) := by
  calc
    _ = L * (F * G) * L' := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R R',right,Matrix.one_mul]
    _ = _ := by rw [density,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,left]

/-- This formulation allows the rows to be the tensor product of two
independently searched slot frames and the columns all other slots. -/
theorem identity_density_gauge_not_oneLine {D : Type} [Fintype D] [DecidableEq D]
    {F : Matrix (D × D) B K} {G : Matrix B (D × D) K}
    (L L' : Matrix (D × D) (D × D) K) (R R' : Matrix B B K)
    (c : K) (hc : c ≠ 0) (left : L * L' = 1) (right : R * R' = 1)
    (density : F * G = c • (1 : Matrix (D × D) (D × D) K))
    (dimension : 1 < Fintype.card D) : ¬OneLine (L * F * R) := by
  have eq := identity_density_gauge F G L L' R R' c left right density
  have rank : 1 < ((L * F * R) * (R' * G * L')).rank := by
    rw [eq,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc),
      Matrix.rank_one,Fintype.card_prod]
    nlinarith
  intro line
  exact rank.not_ge ((Matrix.rank_mul_le_left _ _).trans line.rank_le)

end Holant.Oracle.Transfer
