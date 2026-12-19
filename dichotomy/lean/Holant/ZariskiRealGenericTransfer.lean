import Holant.ZariskiRealNormalization
import Holant.ZariskiRealNormalizedGeneric

/-! The regular projection of a real algebraic source is complex algebraic
when its image is Euclidean closed and field-automorphism invariant. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

variable {I J K : Type} [Fintype I]

theorem exists_real_generic_of_real_density [Countable J] [CommRing K] [Countable K] (φ : K →+* ℂ)
    {P : Ideal (MvPolynomial I ℂ)} [P.IsPrime]
    (hreal : ∀ p ∉ P, ∃ x ∈ realSlice (idealPoints P), MvPolynomial.eval x p ≠ 0)
    {g : (I → ℂ) → J → ℂ} (hg : ∀ j, Regular (fun w => g w j)) :
    ∃ x ∈ realSlice (idealPoints P), GenericOver φ (g '' idealPoints P) (g x) := by
  obtain ⟨d, f, reps, hinj, hint, hreps⟩ := exists_real_normalization P hreal
  let N : AffineNormalization P (Fin d) := ⟨f, hinj, hint, fun j => realCoeff (reps j), hreps⟩
  apply exists_real_generic_of_affineNormalization φ N _ _ hg
  · intro p hp
    obtain ⟨x, hx, hn⟩ := hreal p hp
    exact ⟨x, hx.1, hx.2, hn⟩
  · exact fun w _ => N.base_conj_of_real_reps (fun j => ⟨reps j, rfl⟩) w

theorem hull_eq_of_closed_invariant_real_projection [Field K] [Countable K] [Fintype J]
    (φ : K →+* ℂ) (L : Ideal (MvPolynomial I ℂ)) {g : (I → ℂ) → J → ℂ}
    (hg : ∀ j, Regular (fun w => g w j))
    (hclosed : IsClosed (g '' realSlice (idealPoints L)))
    (hinv : ∀ σ : ℂ ≃+* ℂ, (∀ a, σ (φ a) = φ a) →
      ∀ x ∈ g '' realSlice (idealPoints L), σ ∘ x ∈ g '' realSlice (idealPoints L)) :
    hull (g '' realSlice (idealPoints L)) = g '' realSlice (idealPoints L) := by
  apply hull_eq_of_real_projection φ L hg hclosed hinv
  intro P hp hreal
  let : P.IsPrime := hp
  exact exists_real_generic_of_real_density φ hreal hg

end Holant.Interpolation
