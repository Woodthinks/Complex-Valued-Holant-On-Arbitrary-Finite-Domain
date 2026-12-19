import Holant.ChannelFlagGaussExtension
import Holant.DescentExtension
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Prolongation with rational orders

Choose independent residue variables for a transcendence basis over
the integers. This fixes the restriction to the polynomial algebra
and gives rational orders for arbitrary complex entries, including
all bases and all phases chosen during the descent.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Descent

open MvPolynomial
open scoped Classical
variable {A k : Type} [CommRing A] [Algebra.IsIntegral ℤ A] [Field k]

theorem prolong_rational (f : A →+* ℂ) (h : Function.Injective f) (ρ : A →+* k)
    {p : ℕ} [CharP k p] (hp : p.Prime) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
      (j : k →+* L) (v : Place L) (b : A →+* v.A),
      v.A.subtype.comp b = f ∧ v.reduce.comp b = j.comp ρ ∧ v.Rational p := by
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis ℤ ℂ
  let x : T → ℂ := Subtype.val
  let F := eval₂Hom f x
  have hF : Function.Injective F := by
    let : Algebra A ℂ := f.toAlgebra
    let : NoZeroDivisors A := h.noZeroDivisors f (map_zero f) (map_mul f)
    exact algebraicIndependent_iff_injective_aeval.mp (hT.1.extendScalars_of_isIntegral A)
  let K := FractionRing (MvPolynomial T k)
  let q := algebraMap (MvPolynomial T k) K
  have hq : Function.Injective q := IsFractionRing.injective _ _
  let e : k →+* K := q.comp C
  let : CharP K p := ⟨fun n => by
    rw [← map_natCast e,← map_zero e,e.injective.eq_iff,CharP.cast_eq_zero_iff k p]⟩
  let R : MvPolynomial T A →+* K := q.comp (MvPolynomial.map ρ)
  obtain ⟨L,l,m,c,j,v,B,hι,hφ⟩ := prolong F hF R p
  let b := B.comp (C : A →+* MvPolynomial T A)
  refine ⟨L,l,m,c,j.comp e,v,b,?_,?_,?_⟩
  · ext a
    change (v.A.subtype.comp B) (C a) = f a
    rw [hι]
    exact eval₂_C _ _ _
  · ext a
    change (v.reduce.comp B) (C a) = j (q (C (ρ a)))
    rw [hφ,RingHom.comp_apply]
    exact congrArg j (congrArg q (MvPolynomial.map_C ρ a))
  let u := MvPolynomial.map (σ := T) (algebraMap ℤ A)
  refine v.rational_gauss hp hT (B.comp u) ?_ ?_
  · intro P hP
    change (v.reduce.comp B) (u P) = 0 at hP
    rw [hφ,RingHom.comp_apply,← map_zero j,j.injective.eq_iff] at hP
    change q (MvPolynomial.map ρ (u P)) = 0 at hP
    rw [← map_zero q,hq.eq_iff] at hP
    apply (C_dvd_iff_map_hom_eq_zero (ρ.comp (algebraMap ℤ A)) (p:ℤ) ?_ P).mpr
    · exact (map_map _ _ P).symm.trans hP
    intro a
    change ρ (a : A) = 0 ↔ _
    rw [map_intCast,CharP.intCast_eq_zero_iff k p]
  intro P
  change (v.A.subtype.comp B) (u P) = _
  rw [hι]
  unfold F u
  rw [eval₂Hom_map_hom]
  have hcomp : f.comp (algebraMap ℤ A) = algebraMap ℤ ℂ := by ext; simp
  rw [hcomp]
  rfl

end Holant.Descent
