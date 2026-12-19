import Holant.CartanFlow

/-!
# Reconstruction from the other positions

The sum of the round trips is positive definite when the ranges span.
It is then onto on every invariant subspace, including a compatible torus.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Cartan
open LinearMap Module
open scoped Classical
variable {I : Type} {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)]
  {B : ∀ i, Brackets (A i)} {Q : ∀ i, Form (A i)}

namespace Flow
variable (R : Flow B Q) [Fintype I] (i : I)

def frame : A i →ₗ[ℝ] A i := ∑ j, R.F i j ∘ₗ R.F j i

theorem frame_apply (x : A i) : R.frame i x = ∑ j, R.F i j (R.F j i x) := by
  rw [frame,LinearMap.sum_apply]
  rfl

theorem frame_injective (hc : (⨆ j, LinearMap.range (R.F i j)) = ⊤) :
    Function.Injective (R.frame i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : (∑ j, (Q j).inner (R.F j i x) (R.F j i x)) = 0 := by
    have hz := congrArg (Form.evaluate (Q i) x) hx
    rw [map_zero,R.frame_apply,map_sum] at hz
    refine Eq.trans (Finset.sum_congr rfl ?_) hz
    exact fun j _ => (R.adj i j _ _).symm
  have hv (j : I) : R.F j i x = 0 := by
    apply (Q j).definite
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => show 0 ≤
      (Q j).inner (R.F j i x) (R.F j i x) from (Q j).re_inner_nonneg _)).mp he j
        (Finset.mem_univ _)
  have hr : (⨆ j, LinearMap.range (R.F i j)) ≤ LinearMap.ker (Form.evaluate (Q i) x) := by
    apply iSup_le
    rintro j _ ⟨y,rfl⟩
    rw [LinearMap.mem_ker]
    change (Q i).inner (R.F i j y) x = 0
    rw [R.adj,hv,Form.symm]
    exact map_zero (Form.evaluate (Q j) y)
  rw [hc] at hr
  exact (Q i).definite x (hr (show x ∈ ⊤ from trivial))

theorem reconstruct [FiniteDimensional ℝ (A i)]
    (hc : (⨆ j, LinearMap.range (R.F i j)) = ⊤)
    (U : ∀ j, Submodule ℝ (A j)) (hu : ∀ k j, ∀ z ∈ U j, R.F k j z ∈ U k)
    (x : A i) (hx : x ∈ U i) :
    ∃ y ∈ U i, (∑ j, R.F i j (R.F j i y)) = x := by
  have he {z : A i} (hz : z ∈ U i) : R.frame i z ∈ U i := by
    rw [R.frame_apply]
    exact Submodule.sum_mem _ fun j _ => hu _ _ _ (hu _ _ z hz)
  let H : U i →ₗ[ℝ] U i := (R.frame i).restrict (fun _ => he)
  have hi : Function.Injective H := fun _ _ e =>
    Subtype.ext (R.frame_injective i hc (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi ⟨x,hx⟩
  exact ⟨y,y.property,(R.frame_apply i y).symm.trans (congrArg Subtype.val hy)⟩

end Flow
end Holant.Cartan
