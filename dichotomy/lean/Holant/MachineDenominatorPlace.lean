import Holant.MachineValuation

/-!
# Integral elements and adic orders

A coefficient ring can contain denominators. At a prime lying over
the reduction kernel every element has a denominator outside that
prime in the original Dedekind domain. Consequently the corresponding
adic valuation still has nonnegative order on this entire ring.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.ClassicalSum.OrderFunction
open IsDedekindDomain WithZero

variable {R L B : Type} [CommRing R] [IsDedekindDomain R] [Field L]
variable [Algebra R L] [IsFractionRing R L] [CommRing B]
variable (P : Ideal B) [P.IsPrime] (i : R →+* B) (u : B →+* L)
variable (hu : Function.Injective u) (hi : ∀ x, u (i x) = algebraMap R L x)
variable (v : HeightOneSpectrum R) (hv : v.asIdeal = Ideal.comap i P)
include hu hi hv

omit [P.IsPrime] in
theorem numerator (x : B) : ∃ a b : R, i b ∉ P ∧ x * i b = i a := by
  obtain ⟨n,d,h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (u x)
  have t : i d ∉ P := by
    rw [← Ideal.mem_comap,← hv]
    exact d.property
  rcases h with h|h
  · exact ⟨n,d,t,hu (by rw [map_mul,hi,hi,h])⟩
  · have e : x * i n = i d := hu (by rw [map_mul,hi,hi,h])
    exact ⟨d,n,fun g => t (e ▸ P.mul_mem_left x g),e⟩

theorem regularAt (x : B) :
    v.valuation L (u x) ≤ 1 ∧ (v.valuation L (u x) = 1 ↔ x ∉ P) := by
  obtain ⟨a,b,hb,e⟩ := numerator P i u hu hi v hv x
  have g := congrArg u e
  rw [map_mul,hi,hi] at g
  have q : v.valuation L (algebraMap R L b) = 1 :=
    by rwa [HeightOneSpectrum.valuation_eq_one_iff_notMem,hv,Ideal.mem_comap]
  have w := congrArg (v.valuation L) g
  rw [map_mul,q,mul_one] at w
  rw [w,HeightOneSpectrum.valuation_eq_one_iff_notMem,hv,Ideal.mem_comap,← e]
  refine ⟨v.valuation_le_one _,?_⟩
  simp [Ideal.IsPrime.mul_mem_iff_mem_or_mem, hb]

end Holant.ClassicalSum.OrderFunction
