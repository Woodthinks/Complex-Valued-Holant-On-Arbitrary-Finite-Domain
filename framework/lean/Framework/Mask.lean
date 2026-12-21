import Framework.Height
import Framework.Interpolation

/-! Selection of a face at every homogeneous degree, in the same
coordinates as word interpolation. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Face
open Holant.Interpolation Difference Module

variable {I : Type} {s : Finset ℂ} {H : Set ℂ}

theorem extract [DecidablePred (· ∈ H)] (face : Exposed s H)
    (v : ℕ → I → ℂ) (p : I → ℂ) {a : ℕ}
    (f : I → s → ℕ → ℂ) (sum : ∀ i n, v n i = ∑ j, f i j n)
    (selected : ∀ i, p i = ∑ j, if j.val ∈ H then f i j 0 else 0)
    (ann : ∀ i j, (step j.val ^ (a+1)) (f i j) = 0) :
    p ∈ cone (Set.range v) := by
  classical
  apply mem_cone_of_powers
  intro r
  obtain ⟨G,hG⟩ := face r
  let u := fun j : Fin r → s => ∏ i, (j i).val
  let W := fun (j : Fin r → s) (n : ℕ) (y : Fin r → I) => ∏ i, f (y i) (j i) n
  have kill (j : Fin r → s) : (step (u j)^(r*a+1)) (W j) = 0 := by
    funext n y
    let L : Dual ℂ ((Fin r → I) → ℂ) := LinearMap.proj y
    have eq : L ∘ W j = ∏ i, f (y i) (j i) := by
      funext t
      rw [Finset.prod_apply]
      rfl
    have e := many Finset.univ (fun i => (j i).val) (fun i => f (y i) (j i))
      (fun i => ann _ _)
    rw [Finset.card_univ,Fintype.card_fin] at e
    change (L ∘ ((step (u j)^(r*a+1)) (W j))) n = 0
    rw [map_step,eq,e]
    rfl
  have mem (n : ℕ) : ∑ j, W j n ∈ layer (Set.range v) r := by
    have eq : ∑ j, W j n = power r (v n) := by
      funext y
      simp only [Finset.sum_apply,power,sum,Fintype.prod_sum]
      rfl
    rw [eq]
    exact Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_range_self n))
  have ep : power r p = ∑ j, if u j ∈ G then W j 0 else 0 := by
    funext y
    simp only [power,selected,Fintype.prod_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_ite_zero]
    simp only [Finset.mem_univ,forall_true_left]
    by_cases h : u j ∈ G
    · simp [h,(hG j).mp h,W]
    · simp [h,mt (hG j).mpr h]
  rw [ep]
  exact Difference.select _ _ _ _ kill mem 0

end Holant.Framework.Face
