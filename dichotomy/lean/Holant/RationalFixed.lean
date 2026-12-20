import Holant.ZariskiGenericOrbit
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Perfect

/-! The common fixed field of the abstract field automorphisms of
the complex numbers is the rational field. -/

set_option autoImplicit false

namespace Holant.Interpolation

/-- The argument includes the case where both minimal polynomials vanish. -/
private theorem complex_conjugacy (x y : ℂ) (e : minpoly ℚ x = minpoly ℚ y) :
    ∃ σ : ℂ ≃+* ℂ, σ x = y := by
  have rel (P : MvPolynomial Unit ℚ) :
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun _ => x) P = 0 ↔
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun _ => y) P = 0 := by
    rw [← MvPolynomial.eval₂_const_uniqueAlgEquiv, ← MvPolynomial.eval₂_const_uniqueAlgEquiv,
      ← Polynomial.aeval_def, ← Polynomial.aeval_def, ← minpoly.dvd_iff, ← minpoly.dvd_iff, e]
  obtain ⟨σ, _, hs⟩ := automorphism_of_same_polynomial_relations (algebraMap ℚ ℂ)
    (x := fun _ : Unit => x) (y := fun _ => y) rel
  exact ⟨σ, hs ()⟩

theorem complex_fixed_rational (z : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) :
    ∃ a : ℚ, (a : ℂ) = z := by
  have unique (w : ℂ) (e : minpoly ℚ z = minpoly ℚ w) : z = w := by
    obtain ⟨σ, hσ⟩ := complex_conjugacy z w e
    exact (h σ).symm.trans hσ
  by_cases hz : IsIntegral ℚ z
  · have hs : IsSeparable ℚ z := PerfectField.separable_of_irreducible (minpoly.irreducible hz)
    have mem : z ∈ (⊥ : Subalgebra ℚ ℂ) := by
      by_contra hn
      obtain ⟨w, hne, hw⟩ :=
        (notMem_iff_exists_ne_and_isConjRoot hs (IsAlgClosed.splits _)).mp hn
      exact hne (unique w hw)
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp mem
    exact ⟨a, (eq_ratCast (algebraMap ℚ ℂ) a).symm.trans ha⟩
  · have e := unique (z + algebraMap ℚ ℂ 1) (by
      rw [minpoly.add_algebraMap, minpoly.eq_zero hz, Polynomial.zero_comp])
    rw [map_one] at e
    exact False.elim (one_ne_zero (add_left_cancel (e.symm.trans (add_zero z).symm)))

end Holant.Interpolation
