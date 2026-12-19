import Holant.ChannelFlagRoot

/-!
# From vertexwise termination to the packed criterion

The argument applies component by component. Connectivity, absence
of loops and nonzero partition function are unnecessary. A nonzero
packed tensor is needed to choose one active cell at every vertex.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


variable [Fintype W] [Fintype C] {f : Input K D I} {w : C → D → ℝ}
open Flow

omit [DecidableEq D] in
theorem peak_exists (hn : pack pin f ≠ 0) (hs : Packed.Safe (pack pin f) w) :
    ∃ h, Peaks pin f w h ∧ ∑ v, h v ≤ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  have hex (v : W) := Finset.exists_max_image
    (univ.filter (fun r : I v → D => f v r ≠ 0)) (degree pin w v)
    ⟨layout pin D x v,mem_filter.mpr ⟨mem_univ _,fun h => hx (prod_eq_zero (mem_univ v) h)⟩⟩
  choose a ha hb using hex
  have he (v : W) : f v (a v) ≠ 0 := (mem_filter.mp (ha v)).2
  refine ⟨fun v => degree pin w v (a v),
    fun v => ⟨⟨a v,he v,rfl⟩,fun r hr => hb v r (mem_filter.mpr ⟨mem_univ _,hr⟩)⟩,?_⟩
  have hg : pack pin f ((layout pin D).symm a) ≠ 0 := by
    simp only [pack,Equiv.apply_symm_apply]
    exact prod_ne_zero_iff.mpr fun v _ => he v
  have ht := hs _ hg
  rwa [sum_weight pin,Equiv.apply_symm_apply] at ht

omit [DecidableEq D] in
theorem packed_fixed (h₀ : Frozen pin p f) (hn : pack pin f ≠ 0)
    (hs : Packed.Safe (pack pin f) w) : Scalar p w ∧ Packed.Fixed (pack pin f) w := by
  obtain ⟨h,hp,ht⟩ := peak_exists pin hn hs
  have h₁ (u : W) : 0 ≤ ∑ v ∈ component pin u, h v := by
    by_contra! he
    exact he.ne (at_root pin p h₀ hp u he.le).1
  have hz := all_zero pin h ht h₁
  have he : ∑ v, h v = 0 := by
    rw [← total pin h]
    refine sum_eq_zero fun s hs => ?_
    obtain ⟨v,_,rfl⟩ := mem_image.mp hs
    exact hz v
  constructor
  · exact fun c => (at_root pin p h₀ hp _ (hz (vertex pin c false)).le).2.2 c rfl
  · intro x hx
    rw [sum_weight pin]
    refine Eq.trans (sum_congr rfl fun v _ => ?_) he
    exact (at_root pin p h₀ hp _ (hz v).le).2.1 _ (fun h => hx (prod_eq_zero (mem_univ v) h))

theorem packed_terminal [DecidableEq C] (h : Terminal pin p f) (hn : pack pin f ≠ 0) :
    Packed.Terminal p (pack pin f) := by
  intro g hg w hw
  have h₀ : Frozen pin p (Many.Local.act pin g f) := h g hg
  have hm : pack pin (Many.Local.act pin g f) ≠ 0 := by
    rw [pack_act]
    exact Packed.act_ne g hn
  rw [← pack_act] at hw ⊢
  exact packed_fixed pin p h₀ hm hw


end Physical

end Holant.Channel.Filtration