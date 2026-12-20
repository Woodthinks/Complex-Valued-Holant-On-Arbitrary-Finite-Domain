import Holant.ScalarCoverProbeIntegral

/-! Per-vertex specialization through an eigenvalue-preserving change
of coordinates, including its complex normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 280000
noncomputable section

namespace Holant.Quadratic.Follows
open Matrix Descent
open scoped Classical

variable {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {x y : B → K} {N : Matrix B B K} {M : Matrix A A ℂ}
  (ν : Place K) (f g : A → ν.A) (P : Matrix A A ν.A)

theorem scaled_expectation (mass : ν.reduce (g ⬝ᵥ f) ≠ 0)
    (dual : ν.A.subtype ∘ g = star (ν.A.subtype ∘ f))
    (phase : ℂˣ) (up : P.map ν.A.subtype = phase.val • M)
    (follow : Follows (ν.A.subtype ∘ f) (dualOf (ν.A.subtype ∘ f)) M)
    (test : Follows x y N) (normalized : y ⬝ᵥ x = 1)
    (same : ∀ c : K,P.map ν.reduce *ᵥ (ν.reduce ∘ f) = c • (ν.reduce ∘ f) ↔
      N *ᵥ x = c • x)
    (live : N *ᵥ x ≠ 0) :
    let value := dualOf (ν.A.subtype ∘ f) ⬝ᵥ (M *ᵥ (ν.A.subtype ∘ f))
    ∃ z : ν.A,ν.A.subtype z = phase.val * value ∧
      ν.reduce z = y ⬝ᵥ (N *ᵥ x) ∧ (ν.reduce z ≠ 0 ↔ value ≠ 0) := by
  have scaled : Follows (ν.A.subtype ∘ f)
      ((ν.A.subtype (g ⬝ᵥ f))⁻¹ • (ν.A.subtype ∘ g)) (P.map ν.A.subtype) := by
    rw [up,read,dual]
    exact follow.scaled _
  obtain ⟨z,top,low,h⟩ := integral_expectation ν f g P mass scaled test normalized same live
  let value := dualOf (ν.A.subtype ∘ f) ⬝ᵥ (M *ᵥ (ν.A.subtype ∘ f))
  have eq : ν.A.subtype z = phase.val * value := by
    unfold value
    rw [top,read,act,up,Matrix.smul_mulVec,dotProduct_smul,dualOf_dot,← dual,
      ← read ν.A.subtype g f,smul_eq_mul,mul_div_assoc]
  refine ⟨z,eq,low,h.trans ?_⟩
  rw [eq]
  exact ⟨right_ne_zero_of_mul,mul_ne_zero phase.ne_zero⟩

end Holant.Quadratic.Follows
