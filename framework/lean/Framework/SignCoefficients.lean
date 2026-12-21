import Framework.SignLift
import Framework.TwinLanguage

/-! Algebraic inputs give algebraic lifted tables. Conjugation interchanges the two signs and keeps every real table real. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.SignLayer
open Structure Realification

open scoped ComplexConjugate
variable {D R Q : Type} [Fintype D] [Fintype R] [Fintype Q] [DecidableEq D] [DecidableEq R]
variable (e : Index D R ≃ Q) {n : ℕ} (f : Tensor D n)

theorem algebraic_bit (s b : Bool) : IsAlgebraic ℚ (v s b) := by
  have a : IsAlgebraic ℚ Complex.I :=
    .of_pow (n := 2) (by decide) (by rw [Complex.I_sq];exact isAlgebraic_one.neg)
  have h : IsAlgebraic ℚ (Real.sqrt 2 : ℂ) :=
    .of_pow (n := 2) (by decide) (by
      rw [sqrt_sq,show (2:ℂ)=1+1 by norm_num]
      exact isAlgebraic_one.add isAlgebraic_one)
  have k : IsAlgebraic ℚ ((if b then Complex.I else 1) / (Real.sqrt 2 : ℂ)) := by
    rw [div_eq_mul_inv]
    exact IsAlgebraic.mul (by split;exact a;exact isAlgebraic_one) h.inv
  cases s
  · exact k
  exact Twin.algebraic k

omit [Fintype D] [Fintype R] in
theorem block_alg (j : Index D R) (x : D) (s : Bool) :
    IsAlgebraic ℚ (block j (.inl (x,s))) := by
  rcases j with ⟨i,b⟩|i
  · rw [block]
    split
    · exact algebraic_bit _ _
    exact isAlgebraic_zero
  exact isAlgebraic_zero

theorem algebraic (a : ∀ x, IsAlgebraic ℚ (f x)) (y : Fin n → Q) :
    IsAlgebraic ℚ (lift e f y) := by
  rw [value]
  exact (IsIntegral.sum _ (fun s _ => IsIntegral.sum _ fun x _ =>
    (a x).isIntegral.mul (IsIntegral.prod _ fun _ _ => (block_alg _ _ _).isIntegral))).isAlgebraic

omit [Fintype D] [Fintype R] in
theorem block_conj (j : Index D R) (x : D) (s : Bool) :
    conj (block j (.inl (x,s)))=block j (.inl (x,!s)) := by
  rcases j with ⟨i,b⟩|i
  · by_cases h : i=x <;> simp [block,v,Realification.flip,h]
  simp [block]

theorem real (a : ∀ x, conj (f x)=f x) (y : Fin n → Q) :
    conj (lift e f y)=lift e f y := by
  rw [value]
  simp only [map_sum,map_mul,map_prod,a,block_conj]
  simp only [Fintype.sum_bool]
  exact add_comm _ _

end Holant.Framework.SignLayer
