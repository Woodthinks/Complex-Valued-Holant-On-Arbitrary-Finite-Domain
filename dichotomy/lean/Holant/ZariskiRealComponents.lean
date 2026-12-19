import Holant.ZariskiGenericVariety

/-! Every component of the complex hull of a real algebraic source
contains real points avoiding each proper principal cut. A real generic
point on each component suffices for the closed-invariant projection. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation
open Set
open scoped Classical

variable {I J K : Type} [Fintype I]

omit [Fintype I] in
theorem exists_minimalPrime_point {S : Set (I → ℂ)} {x : I → ℂ} (hx : x ∈ S) :
    ∃ P ∈ (vanishingIdeal S).minimalPrimes, x ∈ idealPoints P := by
  let M := RingHom.ker (MvPolynomial.eval x)
  let : M.IsPrime := RingHom.ker_isPrime _
  have hm : vanishingIdeal S ≤ M := fun _ h => RingHom.mem_ker.mpr (mem_vanishingIdeal.mp h x hx)
  obtain ⟨P,hP,hPM⟩ := Ideal.exists_minimalPrimes_le hm
  exact ⟨P,hP,fun _ hp => RingHom.mem_ker.mp (hPM hp)⟩

theorem exists_point_of_minimalPrime_nonzero {S : Set (I → ℂ)}
    {P : Ideal (MvPolynomial I ℂ)} (hP : P ∈ (vanishingIdeal S).minimalPrimes)
    {g : MvPolynomial I ℂ} (hg : g ∉ P) :
    ∃ x ∈ S, x ∈ idealPoints P ∧ MvPolynomial.eval x g ≠ 0 := by
  let L := vanishingIdeal S
  let components := {Q : Ideal (MvPolynomial I ℂ) // Q ∈ L.minimalPrimes ∧ Q ≠ P}
  let : Fintype components := ((L.finite_minimalPrimes_of_isNoetherianRing _).subset
    (show {Q | Q ∈ L.minimalPrimes ∧ Q ≠ P} ⊆ L.minimalPrimes from fun _ h => h.1)).fintype
  have hsep (Q : components) : ∃ p ∈ Q.val, p ∉ P := by
    by_contra! hh
    have a : Q.val ≤ P := hh
    exact Q.property.2 (le_antisymm a (hP.2 Q.property.1.1 a))
  choose q hq hn using hsep
  let prod := ∏ Q, q Q
  let : P.IsPrime := hP.isPrime
  have hp : prod ∉ P := fun h => by
    obtain ⟨Q,_,hQ⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hn Q hQ
  have hgp : g * prod ∉ L := fun h => hp ((hP.isPrime.mem_or_mem (hP.le h)).resolve_left hg)
  have he : ∃ x ∈ S, MvPolynomial.eval x (g * prod) ≠ 0 := by
    by_contra! h
    exact hgp (mem_vanishingIdeal.mpr h)
  obtain ⟨x,hx,hmul⟩ := he
  rw [map_mul] at hmul
  refine ⟨x,hx,?_,left_ne_zero_of_mul hmul⟩
  obtain ⟨Q,hQ,hxQ⟩ := exists_minimalPrime_point hx
  by_cases hQP : Q = P
  · exact hQP ▸ hxQ
  · exfalso
    apply right_ne_zero_of_mul hmul
    change MvPolynomial.eval x (∏ R, q R) = 0
    rw [map_prod]
    let R : components := ⟨Q,hQ,hQP⟩
    exact Finset.prod_eq_zero (Finset.mem_univ R) (hxQ _ (hq R))

def realSlice (Z : Set (I → ℂ)) : Set (I → ℂ) :=
  {x | x ∈ Z ∧ ∀ i, star (x i) = x i}

theorem minimalPrime_real_dense {L : Ideal (MvPolynomial I ℂ)}
    {P : Ideal (MvPolynomial I ℂ)} (hP : P ∈ (vanishingIdeal (realSlice (idealPoints L))).minimalPrimes)
    {g : MvPolynomial I ℂ} (hg : g ∉ P) :
    ∃ x ∈ realSlice (idealPoints P), MvPolynomial.eval x g ≠ 0 := by
  obtain ⟨x,hx,hxP,hn⟩ := exists_point_of_minimalPrime_nonzero hP hg
  exact ⟨x,⟨hxP,hx.2⟩,hn⟩

omit [Fintype I] in
theorem realSlice_minimalPrime_subset {L : Ideal (MvPolynomial I ℂ)}
    {P : Ideal (MvPolynomial I ℂ)} (hP : P ∈ (vanishingIdeal (realSlice (idealPoints L))).minimalPrimes) :
    realSlice (idealPoints P) ⊆ realSlice (idealPoints L) := by
  intro x hx
  refine ⟨fun p hp => hx.1 _ (hP.le ?_),hx.2⟩
  exact mem_vanishingIdeal.mpr fun y hy => hy.1 _ hp

theorem hull_eq_of_real_projection [Fintype J] [Field K] [Countable K]
    (φ : K →+* ℂ) (L : Ideal (MvPolynomial I ℂ)) {f : (I → ℂ) → J → ℂ}
    (hf : ∀ j, Regular (fun x => f x j))
    (hclosed : IsClosed (f '' realSlice (idealPoints L)))
    (hinv : ∀ σ : ℂ ≃+* ℂ, (∀ k, σ (φ k) = φ k) →
      ∀ x ∈ f '' realSlice (idealPoints L), σ ∘ x ∈ f '' realSlice (idealPoints L))
    (hgeneric : ∀ P : Ideal (MvPolynomial I ℂ), P.IsPrime →
      (∀ g ∉ P, ∃ x ∈ realSlice (idealPoints P), MvPolynomial.eval x g ≠ 0) →
      ∃ x ∈ realSlice (idealPoints P), GenericOver φ (f '' idealPoints P) (f x)) :
    hull (f '' realSlice (idealPoints L)) = f '' realSlice (idealPoints L) := by
  let S := realSlice (idealPoints L)
  let components := {P : Ideal (MvPolynomial I ℂ) // P ∈ (vanishingIdeal S).minimalPrimes}
  let : Fintype components := ((vanishingIdeal S).finite_minimalPrimes_of_isNoetherianRing _).fintype
  have hin (P : components) : hull (f '' idealPoints P.val) ⊆ f '' S := by
    let : P.val.IsPrime := P.property.isPrime
    obtain ⟨x,hx,hxg⟩ := hgeneric P.val P.property.isPrime
      (fun _ hg => minimalPrime_real_dense P.property hg)
    have hxS : x ∈ S := realSlice_minimalPrime_subset P.property hx
    exact hull_regular_image_subset_invariant φ ⟨x,hx.1⟩ hf hclosed hinv ⟨x,hxS,rfl⟩ hxg
  refine Set.Subset.antisymm ?_ (subset_hull _)
  intro y hy
  by_contra hny
  have sep (P : components) : ∃ p : MvPolynomial J ℂ,
      (∀ z ∈ f '' idealPoints P.val, MvPolynomial.eval z p = 0) ∧ MvPolynomial.eval y p ≠ 0 := by
    by_contra! h
    exact hny (hin P h)
  choose q hq hn using sep
  have hqprod : ∀ z ∈ f '' S, MvPolynomial.eval z (∏ P, q P) = 0 := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨P,hP,hzP⟩ := exists_minimalPrime_point hz
    rw [map_prod]
    let Q : components := ⟨P,hP⟩
    exact Finset.prod_eq_zero (Finset.mem_univ Q) (hq Q _ ⟨z,hzP,rfl⟩)
  have hz := hy (∏ P, q P) hqprod
  rw [map_prod] at hz
  exact (Finset.prod_ne_zero_iff.mpr (fun P _ => hn P)) hz

end Holant.Interpolation
