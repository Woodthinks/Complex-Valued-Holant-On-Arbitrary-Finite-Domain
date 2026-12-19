import Holant.DescentUnit
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# A valuation with rational value group on all complex scalars

On a polynomial algebra with algebraically independent residue
variables, division of the content by the prime computes the order.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Descent.Place
open MvPolynomial
open scoped Classical
variable {k ι : Type} [Field k] (v : Place k) {p : ℕ} (hp : p.Prime)

def Rational (v : Place k) (p : ℕ) := ∀ x : ℂ,x ≠ 0 → ∃ q,v.Has p x q

include hp in
theorem gauss_order (b : MvPolynomial ι ℤ →+* v.A)
    (hb : ∀ f,v.reduce (b f) = 0 → C (p:ℤ) ∣ f)
    (f : MvPolynomial ι ℤ) (hf : f ≠ 0) :
    ∃ q,v.Has p (b f : ℂ) q := by
  obtain ⟨m,hm⟩ : ∃ m,f.coeff m ≠ 0 := by
    by_contra! h
    exact hf (MvPolynomial.ext _ _ fun a => by simpa using h a)
  clear hf
  generalize hn : (f.coeff m).natAbs = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hz : v.reduce (b f) = 0
    · obtain ⟨g,rfl⟩ := hb f hz
      rw [coeff_C_mul] at hm hn
      rw [Int.natAbs_mul,Int.natAbs_natCast] at hn
      have hg : g.coeff m ≠ 0 := right_ne_zero_of_mul hm
      have hl : (g.coeff m).natAbs < n := by
        rw [← hn]
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hg) hp.one_lt
      obtain ⟨q,hq⟩ := ih _ hl g hg rfl
      have he : ((b (C (p:ℤ))) : ℂ) = (p:ℂ) := by rw [map_natCast,map_natCast]; simp
      have h₁ : v.Has p ((b (C (p:ℤ))) : ℂ) 1 := by rw [he,Has,power_one hp.ne_zero]
      exact ⟨1+q,by rw [map_mul]; exact h₁.mul hq⟩
    exact ⟨0,by rw [Has,power_zero,map_one]; exact (v.unit_iff _).mp hz⟩

end Holant.Descent.Place
