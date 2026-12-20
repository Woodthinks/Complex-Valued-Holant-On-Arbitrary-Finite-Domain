import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Cast.CharZero

/-! Clearing rational coefficients of a complex polynomial preserves its
monomial support, hence all degree constraints, as well as its zero set. -/

set_option autoImplicit false
namespace Holant.Interpolation
open MvPolynomial

variable {ι : Type} (f : MvPolynomial ι ℂ)
    (h : ∀ d, ∃ a : ℚ, (a : ℂ) = f.coeff d)
include h

theorem clear_integer_equation_support :
    ∃ g : MvPolynomial ι ℤ, g.support = f.support ∧
      ∀ x : ι → ℂ, eval₂ (algebraMap ℤ ℂ) x g = 0 ↔ eval x f = 0 := by
  classical
  let a := fun d => (h d).choose
  let n := ∏ d ∈ f.support, (a d).den
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ => (a d).den_ne_zero
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hr : C (n : ℂ) * f ∈ Set.range (MvPolynomial.map (algebraMap ℤ ℂ)) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨d,hd,rfl⟩ := mem_coeffs_iff.mp hc
    have hd' : d ∈ f.support := by
      rw [mem_support_iff,coeff_C_mul] at hd
      exact mem_support_iff.mpr (right_ne_zero_of_mul hd)
    have hdvd : (a d).den ∣ n := Finset.dvd_prod_of_mem (fun j => (a j).den) hd'
    obtain ⟨k,hk⟩ := hdvd
    have ha : (a d : ℂ) = f.coeff d := (h d).choose_spec
    have hm : ((a d).den : ℂ) * (a d : ℂ) = ((a d).num : ℂ) := by
      simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] using
        congrArg (fun q : ℚ => (q : ℂ)) (Rat.den_mul_eq_num (a d))
    refine ⟨(k : ℤ) * (a d).num,?_⟩
    rw [coeff_C_mul,← ha,hk,Nat.cast_mul,mul_comm ((a d).den : ℂ) (k : ℂ),mul_assoc,hm]
    simp
  obtain ⟨g,hg⟩ := hr
  refine ⟨g,?_,fun x => ?_⟩
  · rw [← support_map_of_injective g (f := algebraMap ℤ ℂ) Int.cast_injective,
      hg,← smul_eq_C_mul,support_smul_eq hn']
  · rw [eval₂_eq_eval_map,hg,map_mul,eval_C,mul_eq_zero,or_iff_right hn']

theorem clear_integer_equation :
    ∃ g : MvPolynomial ι ℤ, ∀ x : ι → ℂ, eval₂ (algebraMap ℤ ℂ) x g = 0 ↔ eval x f = 0 := by
  obtain ⟨g,_,hg⟩ := clear_integer_equation_support f h
  exact ⟨g,hg⟩

end Holant.Interpolation
