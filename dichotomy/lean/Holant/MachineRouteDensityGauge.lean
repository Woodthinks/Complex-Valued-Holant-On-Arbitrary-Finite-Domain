import Holant.MachineRoutePairingTrace

/-! Opposite primal and dual coordinate changes transport a product
density by conjugation on the two visible slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Transfer
open Matrix
open scoped Classical Kronecker

variable {A B C K : Type} [Fintype A] [Fintype B] [Fintype C] [Field K]

theorem paired_density_gauge (F : Matrix (A × B) C K) (G : Matrix C (A × B) K)
    (P : Matrix A A K) (Q : Matrix B B K) (c : K)
    (L L' : Matrix A A K) (R R' : Matrix B B K) (T T' : Matrix C C K)
    (inverse : T * T' = 1) (density : F * G = c • (P ⊗ₖ Q)) :
    (((L ⊗ₖ R) * F * T) * (T' * G * (L' ⊗ₖ R'))) =
      c • ((L * P * L') ⊗ₖ (R * Q * R')) := by
  calc
    _ = (L ⊗ₖ R) * (F * G) * (L' ⊗ₖ R') := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T T',inverse,Matrix.one_mul]
    _ = c • ((L * P * L') ⊗ₖ (R * Q * R')) := by
      rw [density]
      simp only [Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_kronecker_mul]

end Holant.Oracle.Transfer
