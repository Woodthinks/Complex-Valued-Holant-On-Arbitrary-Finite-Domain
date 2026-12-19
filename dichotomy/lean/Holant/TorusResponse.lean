import Holant.TorusGroup
import Holant.TorusLabels

/-! Discarding multiplicities from logarithmic marginal ratios. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X Y D : Type} [Fintype X] [Fintype Y]
    {V : Submodule ℝ (X → ℝ)} {b : X → D}

theorem Names.response (h : Names V b) (a : Y → X) (m u : Y → ℝ)
    (p q : X → ℝ) {c : ℝ} (hc : 0 < c)
    (hp : ∀ i, marginal a m i = Real.exp (p i))
    (hq : ∀ i, c * marginal a (tilt m u) i = Real.exp (q i))
    (he : (fun i => q i - p i - Real.log c) ∈ V) :
    Pattern.response (b ∘ a) m u ∈ onLabels V b := by
  obtain ⟨w,hw,hw'⟩ := h.factor he
  have equal (i) : marginal a (tilt m u) i = marginal a m i * Real.exp (w (b i)) := by
    rw [← hw' i,hp,Real.exp_sub,Real.exp_sub,Real.exp_log hc,← hq i]
    field_simp
  have hm (d : D) : marginal (b ∘ a) (tilt m u) d =
      marginal (b ∘ a) m d * Real.exp (w d) := by
    rw [combine,combine,funext equal]
    exact Weight.factor b (marginal a m) (Real.exp ∘ w) d
  have eq : Pattern.response (b ∘ a) m u = w := by
    funext d
    rw [Pattern.response,hm]
    by_cases hd : d ∈ Set.range b
    · obtain ⟨i,rfl⟩ := hd
      have hpos : 0 < marginal (b ∘ a) m (b i) := by
        rw [combine,show marginal a m = Real.exp ∘ p from funext hp]
        exact (Real.exp_pos (p i)).trans_le (point_le b (Real.exp ∘ p)
          (fun j => (Real.exp_pos _).le) i)
      rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne',Real.log_exp,add_sub_cancel_left]
    have hz := hw.2 d hd
    simp [hz]
  rw [eq]
  exact hw

end Holant.Weight
