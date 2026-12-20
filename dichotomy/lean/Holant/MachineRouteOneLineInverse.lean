import Holant.MachineTransitionPrimalRank

/-! On a one-line tensor, one reciprocal live column gives a reciprocal
for every other live column. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Oracle.Transfer.OneLine
open Matrix ClassicalSum.Cycle
open scoped Classical

variable {A B K : Type} [Fintype A] [Field K] {F : Matrix (A × A) B K}
  (h : OneLine F) (a b : B)
  (Q : Matrix A A K) (first : ketColumn F a * Q = 1 ∧ Q * ketColumn F a = 1)
  (live : ketColumn F b ≠ 0)

include h first live in
theorem live_column_inverse : ∃ R : Matrix A A K,
    ketColumn F b * R = 1 ∧ R * ketColumn F b = 1 := by
  obtain ⟨M,c,hc,columns⟩ := h.column
  have base : Transition.Pure (1 : Matrix A A K) 1 M (c a • Q) := by
    refine ⟨?_,?_,by simp,by simp⟩
    · have e := first.1
      rw [columns a,Matrix.smul_mul] at e
      simpa [Matrix.mul_smul] using e
    · have e := first.2
      rw [columns a,Matrix.mul_smul] at e
      simpa [Matrix.smul_mul] using e
  obtain ⟨z,_,_,pure,_⟩ := column_pure base (show Columns F M from ⟨c,hc,columns⟩) live
  exact ⟨z⁻¹ • (c a • Q),pure.right,pure.left⟩

end Holant.Oracle.Transfer.OneLine
