import Holant.SixExpansion

/-! The moment space has finite dimension even though its coordinates
are indexed by arbitrary linear probes. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Module
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem finite_space (S : Set V) : Module.Finite ℂ (space S) := by
  let b := Module.finBasis ℂ V
  let W := Submodule.span ℂ (Set.range (coefficient (fun i => b i)))
  have : Module.Finite ℂ W := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have he : space S ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,_,rfl⟩
    rw [← b.sum_repr x,expansion]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  exact Module.Finite.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)

theorem maximal_space {I : Type} (P : I → Prop) (F : I → Set V) (i : I) (hi : P i) :
    ∃ j, P j ∧ ∀ k, P k → F j ⊆ F k → space (F j) = space (F k) := by
  have := finite_space (Set.univ : Set V)
  have h (j : I) : finrank ℂ (space (F j)) ≤ finrank ℂ (space (Set.univ : Set V)) :=
    Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Set.subset_univ _)))
  let q (d : ℕ) := ∃ j, P j ∧ finrank ℂ (space (F j)) = d
  have hq : q (finrank ℂ (space (F i))) := ⟨i,hi,rfl⟩
  obtain ⟨j,hj,he⟩ := Nat.findGreatest_spec (h i) hq
  refine ⟨j,hj,?_⟩
  intro k hk hjk
  have := finite_space (F k)
  refine Submodule.eq_of_le_of_finrank_le
    (Submodule.span_mono (Set.image_mono hjk)) ?_
  rw [he]
  exact Nat.le_findGreatest (h k) (show q _ from ⟨k,hk,rfl⟩)

end Holant.Six
