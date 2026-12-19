import Holant.MachineScanToralGates
import Holant.ChannelFlagLocalChange

/-! A supported gate only sees the restriction of a diagonal incidence
factor to the active columns. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel
open Matrix Filtration
open scoped Classical Kronecker

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J]

theorem diagonal_commute_of_stays {K L : Type} [Field K] (p : D → L) (c : L → K)
    (A : Matrix D D K) (h : ∀ i j, A i j ≠ 0 → p i = p j) :
    Commute (diagonal (c ∘ p)) A := by
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases e : A i j = 0
  · simp [e]
  simp only [Function.comp_apply,h i j e,mul_comm]

omit [DecidableEq D] in
theorem commute_expand_supported (U Q R M : Op D) (V : Matrix D J ℂ)
    (l : Q * (U * V) = (U * R) * V) (r : (U * V)ᴴ * Q = Vᴴ * R * Uᴴ)
    (pl : (V * Vᴴ) * M = M) (pr : M * (V * Vᴴ) = M) (comm : Commute R M) :
    Commute Q (expand U M) := by
  unfold Commute SemiconjBy expand
  calc
    Q * (U * M * Uᴴ) = Q * (U * ((V * Vᴴ) * M) * Uᴴ) := by rw [pl]
    _ = (Q * (U * V)) * Vᴴ * M * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * R * ((V * Vᴴ) * M) * Uᴴ := by rw [l]; simp only [Matrix.mul_assoc]
    _ = U * (R * M) * Uᴴ := by rw [pl,Matrix.mul_assoc U]
    _ = U * (M * R) * Uᴴ := by rw [comm.eq]
    _ = U * (M * (V * Vᴴ)) * R * Uᴴ := by rw [pr]; simp only [Matrix.mul_assoc]
    _ = U * M * V * (Vᴴ * R * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = U * (M * (V * Vᴴ)) * Uᴴ * Q := by
      rw [← r,Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = U * M * Uᴴ * Q := by rw [pr]

omit [DecidableEq D] in
theorem commute_expand_supported_pair (U Q R : Op D) (M : Op (D × D)) (V : Matrix D J ℂ)
    (l : Q * (U * V) = (U * R) * V) (r : (U * V)ᴴ * Q = Vᴴ * R * Uᴴ)
    (pl : ((V * Vᴴ) ⊗ₖ (V * Vᴴ)) * M = M)
    (pr : M * ((V * Vᴴ) ⊗ₖ (V * Vᴴ)) = M)
    (comm : Commute (R ⊗ₖ R) M) :
    Commute (Q ⊗ₖ Q) (expand (U ⊗ₖ U) M) := by
  apply commute_expand_supported _ _ _ _ (V ⊗ₖ V) _ _ _ _ comm
  · simp only [← Matrix.mul_kronecker_mul,l]
  · simp only [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,r]
  · simpa only [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul] using pl
  · simpa only [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul] using pr

end Holant.Channel

