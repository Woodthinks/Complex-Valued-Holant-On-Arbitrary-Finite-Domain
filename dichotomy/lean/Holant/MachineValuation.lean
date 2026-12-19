import Holant.ClassicalDeformation
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-!
# A valuation for the scalar deformation

Only the prime above the kernel of reduction is needed. Its order
restricts along an injective homomorphism from any coefficient
subring. Outside the kernel the order is zero. The order at zero is
given an arbitrary positive value, since it is never added.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.ClassicalSum.OrderFunction
open IsDedekindDomain WithZero

variable {A B K : Type} [CommRing A] [CommRing B] [IsDomain A] [Field K]
variable (ρ : A →+* K) (f : A →+* B)
variable [IsDedekindDomain B]

def ofPrime (P : HeightOneSpectrum B) (h : Ideal.comap f P.asIdeal = RingHom.ker ρ)
    (hf : Function.Injective f) : OrderFunction ρ := by
  classical
  have live (z) (hz : z ≠ 0) : f z ≠ 0 := fun e => hz (hf (e.trans (map_zero f).symm))
  exact {
    val := fun z => if z = 0 then 1 else multiplicity P.asIdeal (Ideal.span {f z})
    cut := by
      intro z
      by_cases hz : z = 0
      · simp [hz]
      rw [ite_eq_right hz]
      have t : P.intValuation (f z) = 1 ↔ ρ z ≠ 0 := by
        rw [HeightOneSpectrum.intValuation_eq_one_iff]
        change z ∉ Ideal.comap f P.asIdeal ↔ _
        rw [h,RingHom.mem_ker]
      rw [P.intValuation_eq_exp_neg_multiplicity (live z hz),← exp_zero (M := ℤ),exp_inj] at t
      simpa using t
    add := by
      intro x y hx hy
      rw [ite_eq_right hx,ite_eq_right hy,ite_eq_right (mul_ne_zero hx hy)]
      have v := map_mul P.intValuation (f x) (f y)
      rw [← map_mul f,P.intValuation_eq_exp_neg_multiplicity (live _ (mul_ne_zero hx hy)),
        P.intValuation_eq_exp_neg_multiplicity (live _ hx),P.intValuation_eq_exp_neg_multiplicity
        (live _ hy),← exp_add,exp_inj,← neg_add,neg_inj,← Nat.cast_add] at v
      exact Int.natCast_inj.mp v }

def dedekind (τ : B →+* K) : OrderFunction τ := by
  classical
  by_cases t : RingHom.ker τ = ⊥
  · have e : Function.Injective τ := (RingHom.injective_iff_ker_eq_bot τ).mpr t
    exact {
      val := fun z => if z = 0 then 1 else 0
      cut := by
        intro z
        by_cases hz : z = 0
        · simp [hz]
        simp [hz,show τ z ≠ 0 from fun g => hz (e (g.trans (map_zero τ).symm))]
      add := fun _ _ hx hy => by simp [hx,hy,mul_ne_zero hx hy] }
  · exact ofPrime τ (RingHom.id B) ⟨RingHom.ker τ,RingHom.ker_isPrime τ,t⟩ (Ideal.comap_id _) Function.injective_id

theorem ofIntegral [Algebra A B] [Algebra.IsIntegral A B]
    (hi : Function.Injective (algebraMap A B)) : Nonempty (OrderFunction ρ) := by
  classical
  have : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  obtain ⟨P,hP,t⟩ := (RingHom.ker ρ).exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := B) (((RingHom.injective_iff_ker_eq_bot _).mp hi).le.trans bot_le)
  by_cases h : P = ⊥
  · subst P
    have hz : Function.Injective ρ := by
      rw [RingHom.injective_iff_ker_eq_bot,← t ]
      exact (RingHom.injective_iff_ker_eq_bot _).mp hi
    exact ⟨{
      val := fun z => if z = 0 then 1 else 0
      cut := by
        intro z
        by_cases hx : z = 0
        · simp [hx]
        simp [hx,show ρ z ≠ 0 from fun g => hx (hz (g.trans (map_zero ρ).symm))]
      add := fun _ _ hx hy => by simp [hx,hy,mul_ne_zero hx hy] }⟩
  · exact ⟨ofPrime ρ (algebraMap A B) ⟨P,hP,h⟩ t hi⟩

end Holant.ClassicalSum.OrderFunction
