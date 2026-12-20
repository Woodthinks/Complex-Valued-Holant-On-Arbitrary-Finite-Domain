import Holant.Cone
import Mathlib.Algebra.MvPolynomial.Eval

/-! Restrict an equation to a scalar line. Distinct total degrees give
distinct powers of the scalar parameter, so a polynomial vanishing on
the whole line vanishes there degree by degree. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation
open MvPolynomial

variable {ι : Type}

private theorem eval_degree (p : MvPolynomial ι ℤ) (n : ℕ)
    (h : ∀ d ∈ p.support, n = ∑ i ∈ d.support, d i)
    (x : ι → ℂ) (a : ℂ) :
    eval₂ (algebraMap ℤ ℂ) (a • x) p = eval₂ (algebraMap ℤ ℂ) x p * a ^ n := by
  rw [eval₂_eq,eval₂_eq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,h d hd]
  ring

theorem vanish_degree_parts (s : Finset ℕ) (p : ℕ → MvPolynomial ι ℤ)
    (hp : ∀ n, ∀ d ∈ (p n).support, n = ∑ i ∈ d.support, d i)
    (x : ι → ℂ)
    (hx : ∀ a : ℂ, eval₂ (algebraMap ℤ ℂ) (a • x) (∑ n ∈ s, p n) = 0) :
    ∀ n ∈ s, eval₂ (algebraMap ℤ ℂ) x (p n) = 0 := by
  let c := fun n => eval₂ (algebraMap ℤ ℂ) x (p n)
  have line_eq : (∑ n ∈ s, Polynomial.C (c n) * Polynomial.X ^ n) = 0 := by
    apply Polynomial.funext
    intro a
    rw [Polynomial.eval_finsetSum,Polynomial.eval_zero]
    specialize hx a
    rw [eval₂_sum] at hx
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hx
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      eval_degree _ _ (hp i)]
  intro n hn
  have hz := congrArg (fun P : Polynomial ℂ => P.coeff n) line_eq
  simpa only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_zero,
    Finset.sum_ite_eq,ite_eq_left hn,c] using hz

end Holant.Interpolation
