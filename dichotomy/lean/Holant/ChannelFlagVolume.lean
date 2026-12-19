import Holant.ChannelFlagPivot
import Mathlib.Tactic.Positivity

/-!
# Integer coefficients for all subspace constraints

On an ordered chamber, the volume of the restricted flag is the sum of
the pivot weights of that subspace. The coefficients are exactly zero or
one even at ties. This supplies the matching equations of the flag LP.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

open scoped Classical
variable {n : ℕ}

theorem strict_frame (b : Basis (Fin n) K V) :
    ∃ x, Adapted x b ∧ StrictMono (fun i => x.ht (b i)) := by
  let w := fun i : Fin n => (i.val : ℝ)/((n : ℝ)+1)
  have hp : 0 < (n : ℝ)+1 := by positivity
  have hb : Box w := by
    intro i
    have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (div_nonneg (by positivity) hp.le),
      (div_le_one hp).mpr (by linarith)⟩
  refine ⟨frame b w hb,frame_adapted _ _ _,fun i j hij => ?_⟩
  simp only [frame_at,w]
  exact (div_lt_div_iff_of_pos_right hp).mpr (by exact_mod_cast (show i.val < j.val from hij))

variable [Finite V] [FiniteDimensional K V] [Fintype I] [LinearOrder I]
variable {x y z : Flag K V} {b : Basis I K V}

theorem slice_pivots (hx : Adapted x b) (hs : StrictMono (fun i => x.ht (b i)))
    (hy : Adapted y b) (hm : Monotone (fun i => y.ht (b i))) {u : ℝ} (hu : -2 ≤ u) :
    volume (restrict y (level z u hu)) = ∑ i ∈ pivotsOf b (level z u hu), y.ht (b i) := by
  let c := common x z
  have hcx : Adapted x c := first_common _ _
  have hcz : Adapted z c := second_common _ _
  have le : ∀ v w, x.ht v ≤ x.ht w → y.ht v ≤ y.ht w :=
    fun _ _ => hx.relax hy (fun _ _ h => hm (hs.le_iff_le.mp h))
  have hcy : Adapted y c := fun v j h => le _ _ (hcx v j h)
  obtain ⟨e,he⟩ := matching b c
  have hm₁ := hx.preserve hcx he
  have hm₂ := hy.preserve hcy he
  rw [volume_slice hcy hcz hu]
  refine sum_bij (fun j _ => e j) ?_ (fun _ _ _ _ h => e.injective h) ?_ (fun j _ => (hm₂ j).symm)
  · intro j hj
    rw [pivot_iff hx hs]
    exact ⟨c j,(mem_filter.mp hj).2,c.ne_zero _,(hm₁ j).symm⟩
  · intro i hi
    obtain ⟨v,hv,hn,h⟩ := (pivot_iff hx hs _ _).mp hi
    obtain ⟨j,hj,eq⟩ := hcx.attains hn
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,(hcz v j hj).trans hv⟩,?_⟩
    exact hs.injective ((hm₁ j).trans (eq.symm.trans h))

theorem volume_pivots {b : Basis (Fin n) K V}
    (hy : Adapted y b) (hm : Monotone (fun i => y.ht (b i))) (U : Submodule K V) :
    volume (restrict y U) = ∑ i ∈ pivotsOf b U, y.ht (b i) := by
  obtain ⟨x,hx,hs⟩ := strict_frame b
  have h (T : Submodule K V) : T = U →
      volume (restrict y T) = ∑ i ∈ pivotsOf b T, y.ht (b i) →
      volume (restrict y U) = ∑ i ∈ pivotsOf b U, y.ht (b i) := by
    rintro rfl
    exact id
  exact h _ (marker_zero U) (slice_pivots hx hs hy hm _)

theorem ordered_volume (b : Basis (Fin n) K V) {w : Fin n → ℝ} (h : Box w) (m : Monotone w)
    (U : Submodule K V) : volume (restrict (frame b w h) U) = ∑ i ∈ pivotsOf b U, w i := by
  rw [volume_pivots (frame_adapted b w h) (by simp only [frame_at]; exact m)]
  simp only [frame_at]

end Holant.Channel.Filtration
