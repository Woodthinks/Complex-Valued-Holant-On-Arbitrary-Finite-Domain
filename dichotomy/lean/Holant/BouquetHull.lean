import Holant.BouquetRealPresentation
import Holant.ZariskiRealGenericTransfer

/-! To establish the complex algebraic passing locus, it suffices to
transport the bouquet criterion under field automorphisms and find a
real generic representative on each real-dense affine component. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Directed
open Interpolation

variable {D : Type} [Fintype D] [DecidableEq D]

theorem passes_hull_of_real_generics
    (hinv : ∀ (σ : ℂ ≃+* ℂ) (T : Four D), PassesBase T → PassesBase (σ ∘ T))
    (hgeneric : ∀ P : Ideal (MvPolynomial (PairCoordinates D) ℂ), P.IsPrime →
      (∀ g ∉ P, ∃ x ∈ realSlice (idealPoints P), MvPolynomial.eval x g ≠ 0) →
      ∃ x ∈ realSlice (idealPoints P),
        GenericOver (algebraMap ℚ ℂ) (readPairTensor false false '' idealPoints P)
          (readPairTensor false false x)) :
    hull {T : Four D | PassesBase T} = {T | PassesBase T} := by
  obtain ⟨n,Q,hQ⟩ := passes_real_presentation D
  let L := Ideal.span (Set.range Q)
  have hL : idealPoints L = {x | ∀ j, MvPolynomial.eval x (Q j) = 0} := by
    ext x
    constructor
    · exact fun h j => h _ (Ideal.subset_span ⟨j,rfl⟩)
    · intro h p hp
      have hk : L ≤ RingHom.ker (MvPolynomial.eval x) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact RingHom.mem_ker.mpr (h j)
      exact RingHom.mem_ker.mp (hk hp)
  have he : {T : Four D | PassesBase T} = readPairTensor false false '' realSlice (idealPoints L) := by
    change _ = readPairTensor false false '' realPoints (idealPoints L)
    rwa [hL]
  rw [he]
  apply hull_eq_of_real_projection (algebraMap ℚ ℂ) L (readPairTensor_regular false false)
  · rw [← he]
    exact passes_closed D
  · intro σ _ T hT
    rw [← he] at hT ⊢
    exact hinv σ T hT
  · exact hgeneric

theorem passes_hull_of_field_invariance
    (hinv : ∀ (σ : ℂ ≃+* ℂ) (T : Four D), PassesBase T → PassesBase (σ ∘ T)) :
    hull {T : Four D | PassesBase T} = {T | PassesBase T} := by
  apply passes_hull_of_real_generics hinv
  intro P hp hreal
  let : P.IsPrime := hp
  exact exists_real_generic_of_real_density (algebraMap ℚ ℂ) hreal
    (readPairTensor_regular false false)

end Holant.Directed
