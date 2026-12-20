import Holant.ChannelFlagGaussAvoidance
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Localization.Integral

/-! A finite exceptional set gives a single characteristic bound for
prolonging any reduction on a ring of algebraic numbers. In particular one
can keep the reduction of every algebraic element of an input place. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Descent
open MvPolynomial
open scoped Classical

variable {A k : Type} [CommRing A] [Field k]

/-- Clearing rational denominators in a polynomial relation gives algebraicity
over the integers, which suffices to extend algebraic independence. -/
private theorem algebraic_eval_injective {ι : Type} {x : ι → ℂ}
    (hx : AlgebraicIndependent ℤ x) (f : A →+* ℂ) (h : Function.Injective f)
    (ha : ∀ a, IsAlgebraic ℚ (f a)) :
    Function.Injective (eval₂Hom f x) := by
  let _ : Algebra A ℂ := f.toAlgebra
  let _ : NoZeroDivisors A := h.noZeroDivisors f (map_zero f) (map_mul f)
  have : Algebra.IsAlgebraic ℤ A := ⟨fun a =>
    (isAlgebraic_algHom_iff f.toIntAlgHom h).mp
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (ha a))⟩
  exact algebraicIndependent_iff_injective_aeval.mp (hx.extendScalars A)

/-- Adjoin independent residue variables while preserving the prescribed
reduction on the algebraic coefficients. -/
theorem prolong_algebraic_gauss {ι : Type} {x : ι → ℂ} (hT : IsTranscendenceBasis ℤ x)
    (f : A →+* ℂ) (h : Function.Injective f) (ha : ∀ a, IsAlgebraic ℚ (f a))
    (ρ : A →+* k) {p : ℕ} [CharP k p] :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
      (j : k →+* L) (v : Place L) (b : A →+* v.A),
      v.A.subtype.comp b = f ∧ v.reduce.comp b = j.comp ρ ∧ v.Gauss p x := by
  let K := FractionRing (MvPolynomial ι k)
  let q := algebraMap (MvPolynomial ι k) K
  have hq : Function.Injective q := IsFractionRing.injective _ _
  let e : k →+* K := q.comp C
  let _ : CharP K p := ⟨fun n => by
    rw [← map_natCast e,← map_zero e,e.injective.eq_iff,CharP.cast_eq_zero_iff k p]⟩
  let r : MvPolynomial ι A →+* K := q.comp (MvPolynomial.map ρ)
  obtain ⟨L,l,m,c,j,v,B,hι,hφ⟩ :=
    prolong (eval₂Hom f x) (algebraic_eval_injective hT.1 f h ha) r p
  let b := B.comp (C : A →+* MvPolynomial ι A)
  refine ⟨L,l,m,c,j.comp e,v,b,?_,?_,?_⟩
  · ext a
    change (v.A.subtype.comp B) (C a) = f a
    rw [hι]
    exact eval₂_C _ _ _
  · ext a
    change (v.reduce.comp B) (C a) = j (q (C (ρ a)))
    rw [hφ,RingHom.comp_apply]
    exact congrArg j (congrArg q (MvPolynomial.map_C ρ a))
  let u := MvPolynomial.map (σ := ι) (algebraMap ℤ A)
  refine ⟨B.comp u,?_,?_⟩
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
  unfold u
  rw [hι,eval₂Hom_map_hom]
  have hcomp : f.comp (algebraMap ℤ A) = algebraMap ℤ ℂ := by ext; simp
  rw [hcomp]
  rfl

/-- The bound is chosen before the coefficient ring, the reduction and
the residue characteristic. -/
theorem prolong_algebraic_avoiding {S : Set ℂ} (hs : S.Finite) :
    ∃ n : ℕ, ∀ {A k : Type} [CommRing A] [Field k]
    (f : A →+* ℂ), Function.Injective f → (∀ a, IsAlgebraic ℚ (f a)) →
    ∀ (ρ : A →+* k) {p : ℕ} [CharP k p], p.Prime → n < p →
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
      (j : k →+* L) (v : Place L) (b : A →+* v.A),
      v.A.subtype.comp b = f ∧ v.reduce.comp b = j.comp ρ ∧
      v.Rational p ∧ v.Avoids S := by
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis ℤ ℂ
  obtain ⟨n,hn⟩ := Place.finite_limit hT hs
  refine ⟨n,?_⟩
  intro A k _ _ f h ha ρ p _ hp hl
  obtain ⟨L,l,m,c,j,v,b,hι,hφ,hg⟩ := prolong_algebraic_gauss hT f h ha ρ (p := p)
  exact ⟨L,l,m,c,j,v,b,hι,hφ,hg.rational hp hT,hn v hg hl⟩

namespace Place
variable (u : Place k)

/-- The algebraic numbers belonging to the given valuation ring. -/
def algebraicPart : Subring u.A :=
  (algebraicClosure ℚ ℂ).toSubalgebra.toSubring.comap u.A.subtype

@[simp] theorem mem_algebraicPart (a : u.A) :
    a ∈ u.algebraicPart ↔ IsAlgebraic ℚ (a : ℂ) :=
  mem_algebraicClosure_iff

def algebraicIncl : u.algebraicPart →+* ℂ :=
  u.A.subtype.comp u.algebraicPart.subtype

def algebraicReduce : u.algebraicPart →+* k :=
  u.reduce.comp u.algebraicPart.subtype

@[simp] theorem algebraicIncl_apply (a : u.algebraicPart) :
    u.algebraicIncl a = (a.val : ℂ) := rfl

@[simp] theorem algebraicReduce_apply (a : u.algebraicPart) :
    u.algebraicReduce a = u.reduce a.val := rfl

theorem algebraicIncl_injective : Function.Injective u.algebraicIncl :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem algebraicIncl_isAlgebraic (a : u.algebraicPart) :
    IsAlgebraic ℚ (u.algebraicIncl a) :=
  (u.mem_algebraicPart a.val).mp a.property

end Place

/-- The new rational place agrees with the given place on the entire
algebraic part of its valuation ring, after embedding residue fields. -/
theorem prolong_place_avoiding {S : Set ℂ} (hs : S.Finite) :
    ∃ n : ℕ, ∀ {k : Type} [Field k] (u : Place k) {p : ℕ} [CharP k p],
    p.Prime → n < p →
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
      (j : k →+* L) (v : Place L) (b : u.algebraicPart →+* v.A),
      v.A.subtype.comp b = u.algebraicIncl ∧ v.reduce.comp b = j.comp u.algebraicReduce ∧
      v.Rational p ∧ v.Avoids S := by
  obtain ⟨n,hn⟩ := prolong_algebraic_avoiding hs
  refine ⟨n,?_⟩
  intro k _ u p _ hp hl
  exact hn u.algebraicIncl u.algebraicIncl_injective u.algebraicIncl_isAlgebraic
    u.algebraicReduce hp hl

end Holant.Descent
