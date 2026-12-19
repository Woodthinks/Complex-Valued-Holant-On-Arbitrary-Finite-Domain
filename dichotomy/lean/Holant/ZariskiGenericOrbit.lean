import Holant.ZariskiGeneric
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Generic tuples with the same polynomial relations over a countable
coefficient ring belong to the same field-automorphism orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Interpolation

open scoped Cardinal

private theorem extend_countable_subrings {L : Type} [Field L] [IsAlgClosed L] (hL : ℵ₀ < #L)
    {A B : Subring L} [Countable A] [Countable B] (e : A ≃+* B) :
    ∃ σ : L ≃+* L, ∀ a : A, σ (a : L) = (e a : L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis B L
  have hA := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hs (Cardinal.mk_le_aleph0_iff.mpr inferInstance) hL
  have hB := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht (Cardinal.mk_le_aleph0_iff.mpr inferInstance) hL
  obtain ⟨r⟩ := Cardinal.eq.mp (hA.symm.trans hB)
  let R := Algebra.adjoin A (Set.range (Subtype.val : s → L))
  let S := Algebra.adjoin B (Set.range (Subtype.val : t → L))
  let eR : R ≃+* S := hs.1.aevalEquiv.symm.toRingEquiv.trans
    ((MvPolynomial.renameEquiv A r).toRingEquiv.trans
      ((MvPolynomial.mapEquiv t e).trans ht.1.aevalEquiv.toRingEquiv))
  have hBase (a : A) : eR (algebraMap A R a) = algebraMap B S (e a) := by
    have hP : hs.1.aevalEquiv.symm (algebraMap A R a) = MvPolynomial.C a := by
      apply hs.1.aevalEquiv.injective
      rw [AlgEquiv.apply_symm_apply, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    change ht.1.aevalEquiv ((MvPolynomial.mapEquiv t e)
      ((MvPolynomial.renameEquiv A r) (hs.1.aevalEquiv.symm (algebraMap A R a)))) =
      algebraMap B S (e a)
    rw [hP, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
      MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  let : IsAlgClosure R L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let : IsAlgClosure S L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv L L eR, fun a => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap L L eR (algebraMap A R a)
  rw [hBase] at h
  exact h

private theorem same_kernel_range_equiv {A B : Type} [CommRing A] [Ring B]
    {f g : A →+* B} (h : RingHom.ker f = RingHom.ker g) :
    ∃ e : f.range ≃+* g.range, ∀ a, e (f.rangeRestrict a) = g.rangeRestrict a := by
  let e := f.quotientKerEquivRange.symm.trans
    ((Ideal.quotEquivOfEq h).trans g.quotientKerEquivRange)
  have hm (q : A →+* B) (a : A) :
      q.quotientKerEquivRange (Ideal.Quotient.mk _ a) = q.rangeRestrict a := by
    simp only [RingHom.quotientKerEquivRange, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  exact ⟨e, fun a => by
    simp only [← hm, e, RingEquiv.trans_apply, RingEquiv.symm_apply_apply, Ideal.quotEquivOfEq_mk]⟩

variable {J K : Type} [Countable J] [CommRing K] [Countable K]

/-- Equality of all polynomial vanishing relations produces an
automorphism fixing the coefficient values and carrying one tuple to the other. -/
theorem automorphism_of_same_polynomial_relations (φ : K →+* ℂ) {x y : J → ℂ}
    (h : ∀ P : MvPolynomial J K,
      MvPolynomial.eval₂ φ x P = 0 ↔ MvPolynomial.eval₂ φ y P = 0) :
    ∃ σ : ℂ ≃+* ℂ, (∀ k, σ (φ k) = φ k) ∧ (∀ j, σ (x j) = y j) := by
  let e₁ := MvPolynomial.eval₂Hom φ x
  let e₂ := MvPolynomial.eval₂Hom φ y
  have hk : RingHom.ker e₁ = RingHom.ker e₂ := Ideal.ext fun P => h P
  let : Countable (MvPolynomial J K) :=
    Countable.of_equiv _ AddMonoidAlgebra.coeffEquiv.symm
  let : Countable e₁.range := e₁.rangeRestrict_surjective.countable
  let : Countable e₂.range := e₂.rangeRestrict_surjective.countable
  obtain ⟨e, he⟩ := same_kernel_range_equiv hk
  have hC : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨σ, hσ⟩ := extend_countable_subrings hC e
  have hmap (P : MvPolynomial J K) : σ (e₁ P) = e₂ P := by
    exact (hσ (e₁.rangeRestrict P)).trans (congrArg Subtype.val (he P))
  exact ⟨σ, fun k => by simpa [e₁, e₂] using hmap (MvPolynomial.C k),
    fun j => by simpa [e₁, e₂] using hmap (MvPolynomial.X j)⟩

theorem GenericOver.same_orbit (φ : K →+* ℂ) {S : Set (J → ℂ)} {x y : J → ℂ}
    (hx : GenericOver φ S x) (hy : GenericOver φ S y) :
    ∃ σ : ℂ ≃+* ℂ, (∀ k, σ (φ k) = φ k) ∧ (∀ j, σ (x j) = y j) :=
  automorphism_of_same_polynomial_relations φ (fun P => (hx P).trans (hy P).symm)

omit [Countable J] [Countable K] in
theorem genericOver_hull_iff (φ : K →+* ℂ) (S : Set (J → ℂ)) (x : J → ℂ) :
    GenericOver φ (hull S) x ↔ GenericOver φ S x := by
  have h (P : MvPolynomial J K) :
      (∀ z ∈ hull S, MvPolynomial.eval₂ φ z P = 0) ↔
        ∀ z ∈ S, MvPolynomial.eval₂ φ z P = 0 := by
    constructor
    · exact fun h z hz => h z (subset_hull _ hz)
    · intro h z hz
      simp only [MvPolynomial.eval₂_eq_eval_map] at h ⊢
      exact hz (MvPolynomial.map φ P) h
  simp only [GenericOver, h]

/-- One generic point in a closed automorphism-invariant set forces
the hull into that set as soon as the generic points are dense there. -/
theorem hull_subset_closed_invariant_of_generic_density (φ : K →+* ℂ) {S C : Set (J → ℂ)}
    (hC : IsClosed C)
    (hInv : ∀ σ : ℂ ≃+* ℂ, (∀ k, σ (φ k) = φ k) → ∀ x ∈ C, σ ∘ x ∈ C)
    {x : J → ℂ} (hx : x ∈ C) (hxg : GenericOver φ S x)
    (hd : hull S ⊆ closure {y | GenericOver φ S y}) : hull S ⊆ C := by
  apply hd.trans
  apply closure_minimal _ hC
  intro y hy
  obtain ⟨σ, hfix, hσ⟩ := hxg.same_orbit φ hy
  exact (funext hσ : σ ∘ x = y) ▸ hInv σ hfix x hx

/-- The generic-point transfer applies without any general comparison of
topologies when the hull has a polynomial parametrization. -/
theorem hull_subset_closed_invariant_polynomial_image {I : Type} [Fintype I]
    (φ : K →+* ℂ) {S C : Set (J → ℂ)} {f : (I → ℂ) → J → ℂ}
    (hf : ∀ j, Regular (fun a => f a j)) (hfS : hull S = Set.range f)
    (hC : IsClosed C)
    (hInv : ∀ σ : ℂ ≃+* ℂ, (∀ k, σ (φ k) = φ k) → ∀ x ∈ C, σ ∘ x ∈ C)
    {x : J → ℂ} (hx : x ∈ C) (hxg : GenericOver φ S x) : hull S ⊆ C := by
  apply hull_subset_closed_invariant_of_generic_density φ hC hInv hx hxg
  rw [hfS]
  apply subset_closure.trans
  rw [← closure_generic_polynomial_image φ hf]
  apply closure_mono
  intro y hy
  have hg := hy.2
  rw [← hfS] at hg
  exact (genericOver_hull_iff φ S y).mp hg

end Holant.Interpolation
