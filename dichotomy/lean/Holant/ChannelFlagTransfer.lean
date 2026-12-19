import Holant.ChannelFlagAmalgam
import Holant.ChannelFlagTrack
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Finite systems at large residue characteristics

A polynomial system with no point over the algebraic closure has an
ideal certificate consisting of a nonzero element of the coefficient
domain. For algebraic coefficients that element divides a nonzero
integer. This proof allows noninjective specialization maps.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Extension

open MvPolynomial
open scoped Classical nonZeroDivisors

variable {A I K : Type} [CommRing A] [Field K] [IsAlgClosed K]
    (ι : A →+* K) (S : Set (MvPolynomial I A))

def Witness {L : Type} [Field L] (φ : A →+* L) : Prop :=
  ∃ x : I → L, ∀ p ∈ S, eval₂ φ x p = 0

theorem zero_lift [Finite I] {R : Type} [Field R] (j : K →+* R)
    (φ : MvPolynomial I A →+* R) (he : ∀ a, j (ι a) = φ (C a))
    (h : ∀ p ∈ S, φ p = 0) : Witness S ι := by
  let x : I → R := fun i => φ (X i)
  obtain ⟨y,hy⟩ := specialize j x
  have h₁ : (eval₂Hom j x).comp (MvPolynomial.map ι) = φ := by
    ext <;> simp [he,x]
  have h₂ : (eval y).comp (MvPolynomial.map ι) = eval₂Hom ι y := by
    ext <;> simp
  refine ⟨y,fun p hp => ?_⟩
  have hz : eval₂ j x (MvPolynomial.map ι p) = 0 :=
    (RingHom.congr_fun h₁ p).trans (h p hp)
  exact (RingHom.congr_fun h₂ p).symm.trans (hy _ hz)

theorem certificate [Finite I] [IsDomain A] (hi : Function.Injective ι)
    (h : ¬ Witness S ι) : ∃ a : A, a ≠ 0 ∧ C a ∈ Ideal.span S := by
  by_contra! hn
  have hd : Disjoint (Ideal.span S : Set (MvPolynomial I A))
      ((A⁰.map C : Submonoid (MvPolynomial I A)) : Set _) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hp ⟨a,ha,rfl⟩
    exact hn a (nonZeroDivisors.ne_zero ha) hp
  obtain ⟨m,hm,hl,hdis⟩ := (Ideal.span S).exists_le_prime_disjoint _ hd
  let q := Ideal.Quotient.mk m
  let f := q.comp (C : A →+* MvPolynomial I A)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    by_contra e
    exact Set.disjoint_left.mp hdis (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      ⟨a,mem_nonZeroDivisors_of_ne_zero e,rfl⟩
  obtain ⟨R,_,j,l,he⟩ := domains ι f hi hf
  apply h
  apply zero_lift ι S j (l.comp q) he
  intro p hp
  have e : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hl (Ideal.subset_span hp))
  simp only [RingHom.comp_apply,e,map_zero]

theorem nonzero_bound [IsDomain A] {a : A} (ha : IsAlgebraic ℤ a) (hn : a ≠ 0) :
    ∃ N : ℕ, ∀ (L : Type) [Field L] (φ : A →+* L), N < ringChar L → φ a ≠ 0 := by
  obtain ⟨b,hb,c,e⟩ := ha.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hn)
  refine ⟨b.natAbs,fun L _ φ hp h => ?_⟩
  have hz := congrArg φ e
  change φ (b : A) = φ (a*c) at hz
  simp only [map_intCast,map_mul,h,zero_mul] at hz
  have hd := (CharP.intCast_eq_zero_iff L (ringChar L) b).mp hz
  have he : ringChar L ∣ b.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) he)

theorem large [Finite I] [IsDomain A] (halg : ∀ a : A, IsAlgebraic ℤ a)
    (hi : Function.Injective ι) (h : ¬ Witness S ι) :
    ∃ N : ℕ, ∀ (L : Type) [Field L] (φ : A →+* L), N < ringChar L → ¬ Witness S φ := by
  obtain ⟨a,hn,e⟩ := certificate ι S hi h
  obtain ⟨N,hN⟩ := nonzero_bound (halg a) hn
  refine ⟨N,fun L _ φ hp he => ?_⟩
  obtain ⟨x,hx⟩ := he
  have hl : Ideal.span S ≤ RingHom.ker (eval₂Hom φ x) :=
    Ideal.span_le.mpr fun p hh => RingHom.mem_ker.mpr (hx p hh)
  apply hN L φ hp
  simpa using RingHom.mem_ker.mp (hl e)

end Holant.Channel.Filtration.Extension