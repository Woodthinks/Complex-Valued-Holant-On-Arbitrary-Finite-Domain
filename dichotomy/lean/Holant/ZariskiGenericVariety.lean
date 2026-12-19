import Holant.ZariskiConstructible
import Holant.ZariskiGenericOrbit

/-! On a prime affine variety the countably many dense open tests can
be imposed simultaneously. This also applies to the algebraic hull of
a regular image of such a variety. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation
open Set

variable {I J K : Type} [Fintype I]

theorem closure_generic_idealPoints [CommRing K] [Countable K]
    (φ : K →+* ℂ) (P : Ideal (MvPolynomial I ℂ)) [P.IsPrime] :
    closure {x | x ∈ idealPoints P ∧ GenericOver φ (idealPoints P) x} = idealPoints P := by
  let f (x : idealPoints P) : I → ℂ := x.val
  have hr : range f = idealPoints P := Subtype.range_coe
  let : CompleteSpace (idealPoints P) :=
    (idealPoints_closed P).isComplete.completeSpace_coe
  have hd : Dense {x | GenericOver φ (range f) (f x)} := by
    apply dense_generic_of_tests φ f
    · intro Q
      rw [show {x | MvPolynomial.eval₂ φ (f x) Q ≠ 0} =
        f ⁻¹' {x | MvPolynomial.eval x (MvPolynomial.map φ Q) ≠ 0} by
          simp only [MvPolynomial.eval₂_eq_eval_map, preimage_ofPred_eq]]
      exact (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const).preimage
        continuous_subtype_val
    · intro Q hQ
      let p := MvPolynomial.map φ Q
      obtain ⟨y,hy⟩ := hQ
      have hp : p ∉ P := fun h => hy (by
        rw [MvPolynomial.eval₂_eq_eval_map]
        exact y.property p h)
      apply Subtype.dense_iff.mpr
      intro x hx
      refine closure_mono ?_ (mem_closure_idealPoints_nonzero hp hx)
      intro z hz
      refine ⟨⟨z,hz.1⟩, ?_,rfl⟩
      change MvPolynomial.eval₂ φ z Q ≠ 0
      rw [MvPolynomial.eval₂_eq_eval_map]
      exact hz.2
  rw [← hr]
  rw [closure_generic_of_dense φ continuous_subtype_val hd, hr, (idealPoints_closed P).closure_eq]

theorem vanishingIdeal_regular_image_isPrime {P : Ideal (MvPolynomial I ℂ)} [P.IsPrime]
    (hne : (idealPoints P).Nonempty) {f : (I → ℂ) → J → ℂ}
    (hf : ∀ j, Regular (fun x => f x j)) :
    (vanishingIdeal (f '' idealPoints P)).IsPrime := by
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨x,hx⟩ := hne
    have h1 : (1 : MvPolynomial J ℂ) ∈ vanishingIdeal (f '' idealPoints P) := by rw [h]; trivial
    have hz := mem_vanishingIdeal.mp h1 (f x) ⟨x,hx,rfl⟩
    simp at hz
  · intro a b hab
    by_cases ha : a ∈ vanishingIdeal (f '' idealPoints P)
    · exact Or.inl ha
    apply Or.inr
    obtain ⟨g,hg⟩ := Regular.eval hf a
    have ng : g ∉ P := fun hgP => ha (mem_vanishingIdeal.mpr (by
      rintro _ ⟨x,hx,rfl⟩
      exact (hg x).symm.trans (hx _ hgP)))
    apply mem_vanishingIdeal.mpr
    rintro _ ⟨x,hx,rfl⟩
    have hclosed : IsClosed {y : I → ℂ | MvPolynomial.eval (f y) b = 0} :=
      isClosed_eq (Regular.eval hf b).continuous continuous_const
    suffices x ∈ {y : I → ℂ | MvPolynomial.eval (f y) b = 0} from this
    apply closure_minimal _ hclosed (mem_closure_idealPoints_nonzero ng hx)
    intro y hy
    have e := mem_vanishingIdeal.mp hab (f y) ⟨y,hy.1,rfl⟩
    rw [map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (fun h => hy.2 ((hg y).trans h))

/-- A generic point of the regular image that lies in a closed
automorphism-invariant set brings the entire algebraic hull with it. -/
theorem hull_regular_image_subset_invariant [Fintype J] [Field K] [Countable K]
    (φ : K →+* ℂ) {P : Ideal (MvPolynomial I ℂ)} [P.IsPrime]
    (hne : (idealPoints P).Nonempty) {f : (I → ℂ) → J → ℂ}
    (hf : ∀ j, Regular (fun x => f x j)) {C : Set (J → ℂ)} (hC : IsClosed C)
    (hInv : ∀ σ : ℂ ≃+* ℂ, (∀ c, σ (φ c) = φ c) → ∀ y ∈ C, σ ∘ y ∈ C)
    {y : J → ℂ} (hy : y ∈ C) (hgeneric : GenericOver φ (f '' idealPoints P) y) :
    hull (f '' idealPoints P) ⊆ C := by
  let J₀ := vanishingIdeal (f '' idealPoints P)
  let : J₀.IsPrime := vanishingIdeal_regular_image_isPrime hne hf
  have he : idealPoints J₀ = hull (f '' idealPoints P) := idealPoints_vanishingIdeal _
  apply hull_subset_closed_invariant_of_generic_density φ hC hInv hy hgeneric
  rw [← he, ← closure_generic_idealPoints φ J₀]
  apply closure_mono
  intro z hz
  exact (genericOver_hull_iff φ _ _).mp (he ▸ hz.2)

end Holant.Interpolation
