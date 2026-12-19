import Holant.TorusLabels

/-! Relabeling a torus through an equivalence of coordinate sets. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X Y D : Type} {U : Submodule ℝ (X → ℝ)} {V : Submodule ℝ (Y → ℝ)}
    (e : X ≃ Y) {a : X → D} {b : Y → D}
    (hs : ∀ z, (z ∘ e.symm) ∈ V ↔ z ∈ U) (he : ∀ x, b (e x) = a x)

include hs he in
theorem Names.change (ha : Names U a) : Names V b := by
  intro x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [he,he,ha x y]
  constructor
  · intro h z hz
    apply h (z ∘ e)
    rw [← hs]
    simpa [Function.comp_def] using hz
  intro h z hz
  simpa using h _ ((hs z).mpr hz)

include hs he in
theorem labels_eq : onLabels V b = onLabels U a := by
  have eq : b = a ∘ e.symm := by
    funext y
    rw [Function.comp_apply,← he,e.apply_symm_apply]
  have hr : Set.range b = Set.range a := by
    rw [eq]
    exact Function.Surjective.range_comp e.symm.surjective a
  ext u
  change (u ∘ b ∈ V ∧ ∀ d, d ∉ Set.range b → u d = 0) ↔
    (u ∘ a ∈ U ∧ ∀ d, d ∉ Set.range a → u d = 0)
  rw [hr,eq]
  exact and_congr (hs (u ∘ a)) Iff.rfl

end Holant.Weight
