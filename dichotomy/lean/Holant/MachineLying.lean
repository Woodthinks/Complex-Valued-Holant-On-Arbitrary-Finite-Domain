import Holant.MachineDenominatorPlace
import Holant.MachineAdic

/-!
# Lifting a prime of an arbitrary coefficient ring

We enlarge the ring integrally so that it contains the Dedekind
order of the field. The prime over the kernel gives a discrete order
unless its contraction to the Dedekind order is zero, in which case
reduction is injective.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.ClassicalSum.OrderFunction
open IsDedekindDomain

variable {A R L B K : Type} [CommRing R] [IsDedekindDomain R] [Field L]
variable [Algebra R L] [IsFractionRing R L] [CommRing B] [CommRing A] [IsDomain A] [Field K]

theorem zero_prime (P : Ideal B) (i : R →+* B) (u : B →+* L) (hu : Function.Injective u)
    (hi : ∀ x, u (i x) = algebraMap R L x) (h : Ideal.comap i P = ⊥) : P = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  obtain ⟨a,b,hb,q⟩ := IsFractionRing.div_surjective R (u z)
  have nz : algebraMap R L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have t : i a = z * i b := hu (by rw [map_mul,hi,hi]; exact (div_eq_iff nz).mp q)
  have ha : a ∈ Ideal.comap i P := by
    rw [Ideal.mem_comap,t]
    exact P.mul_mem_right _ hz
  rw [h,Ideal.mem_bot] at ha
  rw [ha,map_zero,zero_div] at q
  exact Ideal.mem_bot.mpr (hu (q.symm.trans (map_zero u).symm))

theorem overOrder (ρ : A →+* K) (j : A →+* B) (hj : Function.Injective j)
    (P : Ideal B) [P.IsPrime] (hρ : Ideal.comap j P = RingHom.ker ρ)
    (i : R →+* B) (u : B →+* L) (hu : Function.Injective u)
    (hi : ∀ x, u (i x) = algebraMap R L x) : Nonempty (OrderFunction ρ) := by
  classical
  by_cases h : Ideal.comap i P = ⊥
  · have t := zero_prime P i u hu hi h
    have z : Function.Injective ρ := by
      rw [RingHom.injective_iff_ker_eq_bot,← hρ,t]
      exact (RingHom.injective_iff_ker_eq_bot _).mp hj
    exact ⟨injective ρ z⟩
  let v : HeightOneSpectrum R := ⟨Ideal.comap i P,Ideal.IsPrime.comap i,h⟩
  refine ⟨ofValuation ρ (u.comp j) (hu.comp hj) (v.valuation L) ?_⟩
  intro x
  have t := regularAt P i u hu hi v rfl (j x)
  change _ ∧ (_ ↔ x ∉ Ideal.comap j P) at t
  rwa [hρ,RingHom.mem_ker] at t

end Holant.ClassicalSum.OrderFunction
