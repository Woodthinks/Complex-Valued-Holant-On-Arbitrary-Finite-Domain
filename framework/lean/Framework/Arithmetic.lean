import Framework.Queries
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! The arithmetic tag used to recover two coordinates from one real
evaluation. Only the inequality ℓ > 3 and β² = ℓ are needed for nonvanishing. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Framework.Realification
open scoped ComplexConjugate

def alpha (β : ℝ) : ℂ := ⟨1,β⟩

theorem norm_alpha (β : ℝ) (l : ℕ) (hb : β^2 = (l : ℝ)) :
    alpha β * conj (alpha β) = 1 + (l : ℂ) := by
  apply Complex.ext <;> simp [alpha,Complex.mul_re,Complex.mul_im,← sq,hb]

theorem alpha_ne (β : ℝ) : alpha β ≠ 0 := fun h => one_ne_zero (α := ℝ)
  (congrArg Complex.re h)

theorem fraction_not_integral {l : ℕ} (h : 3 < l) :
    ¬ IsIntegral ℤ ((4 : ℂ)/(1+l)) := by
  intro hx
  let q : ℚ := 4 / (1 + l)
  have he : IsIntegral ℤ (algebraMap ℚ ℂ q) := by simpa [q] using hx
  have hq := isIntegral_algebraMap_iff.mp he
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  change (z : ℚ) = q at hz
  have hp : 0 < (z : ℚ) := by rw [hz]; unfold q; positivity
  have hu : (z : ℚ) < 1 := by
    rw [hz]
    have hh : (3 : ℚ) < l := by exact_mod_cast h
    exact (div_lt_one (by positivity : (0:ℚ) < 1+l)).mpr (by linarith)
  have h₁ : 0 < z := by exact_mod_cast hp
  have h₂ : z < 1 := by exact_mod_cast hu
  omega

theorem tag_nontorsion {β : ℝ} {l : ℕ} (h : 3 < l) (hb : β^2 = (l : ℝ))
    {n : ℕ} (hn : 0 < n) : (alpha β / conj (alpha β))^n ≠ 1 := by
  intro e
  let r := alpha β / conj (alpha β)
  have hr : IsIntegral ℤ r := IsIntegral.of_pow hn (e.symm ▸ isIntegral_one)
  have hi : IsIntegral ℤ r⁻¹ := by
    apply IsIntegral.of_pow hn
    rw [inv_pow,show r^n=1 from e,inv_one]
    exact isIntegral_one
  have h2 : IsIntegral ℤ (2 : ℂ) := by
    simpa only [one_add_one_eq_two] using (isIntegral_one (R := ℤ) (B := ℂ)).add isIntegral_one
  have id : r+r⁻¹+2=(4:ℂ)/(1+l) := by
    have hs : alpha β + conj (alpha β) = 2 := by
      rw [Complex.add_conj]
      norm_num [alpha]
    have h0 := alpha_ne β
    have h1 : conj (alpha β) ≠ 0 := by simpa using h0
    rw [← norm_alpha β l hb]
    unfold r
    rw [inv_div]
    field_simp
    linear_combination (alpha β + conj (alpha β) + 2) * hs
  apply fraction_not_integral h
  rw [← id]
  exact (hr.add hi).add h2

theorem tag_nonzero {β : ℝ} {l : ℕ} (h : 3 < l) (hb : β^2 = (l : ℝ))
    {n : ℕ} (hn : 0 < n) : (alpha β ^ n).re ≠ 0 ∧ (alpha β ^ n).im ≠ 0 := by
  have he : (alpha β ^ n)^2 ≠ conj ((alpha β ^ n)^2) := by
    intro eq
    apply tag_nontorsion h hb (Nat.mul_pos hn (by decide : 0 < 2))
    rw [div_pow, pow_mul,pow_mul, ← map_pow,← map_pow,← eq]
    exact div_self (pow_ne_zero _ (pow_ne_zero _ (alpha_ne β)))
  rw [Ne,eq_comm,Complex.conj_eq_iff_im,sq,Complex.mul_im] at he
  constructor
  · intro g; simp [g] at he
  · intro g; simp [g] at he

end Holant.Framework.Realification
