import Holant.ChannelFlagComponent
import Holant.ChannelFlagPack

/-!
# Localizing weights to a single component

At a terminal tuple a component with nonpositive sum of maximal
weights must have sum zero. The localized edge weights have only
changed by scalars on that component.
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


variable [Fintype W] [Fintype C]

open Flow

def localize (w : C → D → ℝ) (u : W) (z : C → ℝ) (c : C) (i : D) :=
  (if vertex pin c false ∈ component pin u then w c i else 0) + z c

omit [Fintype D] [DecidableEq D] [∀ v, DecidableEq (I v)] in
theorem degree_localize (w : C → D → ℝ) (u : W) (z : C → ℝ) (v : W) (r : I v → D) :
    degree pin (localize pin w u z) v r =
      (if v ∈ component pin u then degree pin w v r else 0) + Flow.div pin z v := by
  unfold localize
  rw [degree_add pin (fun c i => if vertex pin c false ∈ component pin u then w c i else 0)
    (fun c _ => z c)]
  apply congrArg (· + Flow.div pin z v)
  have he (i : I v) : vertex pin (edge pin v i) false ∈ component pin u ↔
      v ∈ component pin u := by
    rw [mem_component,mem_component]
    exact ⟨fun h => h.trans (touches pin v i),fun h => h.trans (touches pin v i).symm⟩
  by_cases h : v ∈ component pin u
  · simp only [degree,he,h,ite_true]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun i _ => ?_
    cases dual pin v i <;> simp [signed,he,h]

def Peaks (f : Input K D I) (w : C → D → ℝ) (h : W → ℝ) :=
  ∀ v, (∃ r, f v r ≠ 0 ∧ degree pin w v r = h v) ∧
    ∀ r, f v r ≠ 0 → degree pin w v r ≤ h v

def Frozen (f : Input K D I) := ∀ w, Safe pin f w → Scalar p w ∧ Fixed pin f w

variable {f : Input K D I} {w : C → D → ℝ} {h : W → ℝ}

omit [Fintype D] [DecidableEq D] [∀ v, DecidableEq (I v)] in
theorem at_root (h₀ : Frozen pin p f) (hp : Peaks pin f w h) (u : W)
    (hu : ∑ v ∈ component pin u, h v ≤ 0) :
    (∑ v ∈ component pin u, h v = 0) ∧ (∀ r, f u r ≠ 0 → degree pin w u r = h u) ∧
      ∀ c, vertex pin c false = u → ∀ i j, p c i = p c j → w c i = w c j := by
  obtain ⟨z,hz⟩ := concentrate pin u h
  have hn : Safe pin f (localize pin w u z) := by
    intro v r hr
    rw [degree_localize,hz]
    have htot : (∑ v ∈ component pin u, h v) * delta u v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hu (by unfold delta; split <;> norm_num)
    split
    · linarith [(hp v).2 r hr]
    · linarith
  obtain ⟨hc,hf⟩ := h₀ _ hn
  have hm (r : I u → D) (hr : f u r ≠ 0) :
      degree pin w u r + ((∑ v ∈ component pin u, h v) - h u) = 0 := by
    have e := hf u r hr
    rwa [degree_localize,hz,ite_eq_left (Flow.root pin u),ite_eq_left (Flow.root pin u),
      show delta u u = 1 by simp [delta],mul_one] at e
  obtain ⟨a,ha,he⟩ := (hp u).1
  have ht : ∑ v ∈ component pin u, h v = 0 := by linarith [hm a ha]
  refine ⟨ht,fun r hr => by linarith [hm r hr],?_⟩
  intro c e i j hij
  have q := hc c i j hij
  have hq : vertex pin c false ∈ component pin u := by rw [e]; exact Flow.root pin u
  simpa [localize,hq] using q


end Physical

end Holant.Channel.Filtration