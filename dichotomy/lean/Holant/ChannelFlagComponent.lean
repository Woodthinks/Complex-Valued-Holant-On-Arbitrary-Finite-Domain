import Holant.ChannelFlagFlow

/-!
# Concentrating component imbalances

For each component arbitrary vertex loads are equivalent, under
scalar edge changes, to their sum concentrated at a chosen root.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Flow

open Module Finset Physical
open scoped Classical

variable {C W : Type} {I : W → Type} [∀ v, Fintype (I v)]
  (pin : (Σ v, I v) ≃ C × Bool)


variable [Fintype W]

def component (u : W) := univ.filter (Join pin u)

theorem mem_component {u v : W} : v ∈ component pin u ↔ Join pin u v := by simp [component]

theorem root (u : W) : u ∈ component pin u := (mem_component _).mpr (refl pin u)

theorem component_eq {u v : W} : component pin v = component pin u ↔ Join pin u v := by
  constructor
  · intro h
    exact (mem_component _).mp (h ▸ root pin v)
  · intro h
    ext a
    rw [mem_component,mem_component]
    exact ⟨h.trans, h.symm.trans⟩

theorem concentrate (u : W) (h : W → ℝ) :
    ∃ z, ∀ a, div pin z a = (∑ v ∈ component pin u, h v) * delta u a -
      if a ∈ component pin u then h a else 0 := by
  have g (v : W) (hv : v ∈ component pin u) :
      ∃ z, ∀ a, div pin z a = delta u a - delta v a := (mem_component _).mp hv
  choose! z hz using g
  refine ⟨fun c => ∑ v ∈ component pin u, h v * z v c,fun a => ?_⟩
  rw [div_sum pin (fun v c => h v * z v c)]
  calc
    _ = ∑ v ∈ component pin u, h v * (delta u a - delta v a) := by
      refine sum_congr rfl fun v hv => ?_
      rw [div_scale,hz v hv]
    _ = _ := by simp [mul_sub,sum_sub_distrib,delta,mul_ite]

theorem total (h : W → ℝ) :
    ∑ s ∈ univ.image (component pin), (∑ v ∈ s, h v) = ∑ v, h v := by
  have he := sum_fiberwise_of_maps_to
    (s := (univ : Finset W)) (g := component pin) (t := univ.image (component pin))
    (fun v hv => mem_image_of_mem _ hv) h
  apply Eq.trans _ he
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨u,_,rfl⟩ := mem_image.mp hs
  have e : univ.filter (fun v => component pin v = component pin u) = component pin u := by
    ext v
    simp [component_eq pin,mem_component pin]
  rw [e]

theorem all_zero (h : W → ℝ) (hs : ∑ v, h v ≤ 0)
    (hc : ∀ u, 0 ≤ ∑ v ∈ component pin u, h v) (u : W) :
    ∑ v ∈ component pin u, h v = 0 := by
  rw [← total pin] at hs
  refine le_antisymm (le_trans ?_ hs) (hc u)
  refine single_le_sum (f := fun s : Finset W => ∑ v ∈ s, h v) ?_
    (mem_image_of_mem _ (mem_univ u))
  intro s h
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  exact hc v


end Flow

end Holant.Channel.Filtration