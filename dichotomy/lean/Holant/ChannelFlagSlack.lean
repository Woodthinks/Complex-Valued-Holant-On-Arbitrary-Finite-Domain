import Holant.ChannelFlagProject
import Holant.ChannelFlagConstraint

/-!
# Quantitative strict descent

Slack is the maximum allowed weight of a residual after subtracting a
vector from the span of a family of orbits. Weight projections let us
use one subtraction for two different filtrations in a common frame.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

open Physical (Group)

namespace Powers


open Extension

variable {n : ℕ} {S : Set (Tensor K C D)} {f : Tensor K C D} {r : ℝ}
    {w u v : C → D → ℝ}

def Low (w : C → D → ℝ) (r : ℝ) (z : Layer K C D n) :=
  ∀ a, z a ≠ 0 → score w a ≤ r

def Slack (n : ℕ) (S : Set (Tensor K C D)) (f : Tensor K C D) (w : C → D → ℝ) (r : ℝ) :=
  ∃ z ∈ space n S, Low w r (tensor n f - z)

theorem Low.move_le {z : Layer K C D n} (h : Low u r z)
    {g : Group K C D} (hg : Filtered u v g) : Low v r (move n g z) := by
  intro a ha
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero ha
  apply le_trans _ (h ⟨a.1,y⟩ (right_ne_zero_of_mul hy))
  refine sum_le_sum fun i _ => hg.lower ?_
  exact fun e => left_ne_zero_of_mul hy (prod_eq_zero (mem_univ i) e)

theorem Slack.act_le (h : Slack n S f u r) {g : Group K C D} (hg : Filtered u v g) :
    Slack n S (act g f) v r := by
  obtain ⟨z,hz,hl⟩ := h
  refine ⟨move n g z,invariant g hz,?_⟩
  simpa only [map_sub,move_tensor] using hl.move_le hg

theorem Slack.zero (h : Slack n S f w r) (hr : r < 0) (hf : Safe f w)
    [Infinite K] : tensor n (grade f w) ∈ space n S := by
  obtain ⟨z,hz,hl⟩ := h
  rw [tensor_grade hf]
  convert project (· = 0) w hz using 1
  funext a
  unfold mask
  split
  · rename_i ha
    by_contra hn
    exact hr.not_ge (ha ▸ hl a (sub_ne_zero.mpr hn))
  · rfl

theorem Slack.start (hf : Safe f w) (h : tensor n (grade f w) ∈ space n S) :
    ∃ r < 0, Slack n S f w r := by
  let z := tensor n (grade f w)
  let A := (univ : Finset (Term C D n)).filter fun a => tensor n f a ≠ z a
  by_cases hn : A.Nonempty
  · obtain ⟨a,ha,hm⟩ := A.exists_max_image (score w) hn
    refine ⟨score w a,?_,z,h,fun b hb => hm b ?_⟩
    · have e := (mem_filter.mp ha).2
      rw [show z = _ from tensor_grade hf n,mask] at e
      split at e
      · contradiction
      · exact (nonpos hf _ e).lt_of_ne ‹_›
    · exact mem_filter.mpr ⟨mem_univ _,sub_ne_zero.mp hb⟩
  · refine ⟨-1,neg_one_lt_zero,z,h,fun a ha => ?_⟩
    exact False.elim (hn ⟨a,mem_filter.mpr ⟨mem_univ _,sub_ne_zero.mp ha⟩⟩)

theorem Slack.joint [Infinite K] (h₁ : Slack n S f u r) (h₂ : Slack n S f v r) :
    ∃ z ∈ space n S, Low u r (tensor n f - z) ∧ Low v r (tensor n f - z) := by
  obtain ⟨a,ha,hx⟩ := h₁
  obtain ⟨b,hb,hy⟩ := h₂
  let z := mask (fun i => r < score u i) a + mask (fun i => ¬ r < score u i) b
  have hz : z ∈ space n S :=
    (space n S).add_mem (project (r < ·) u ha) (project (fun x => ¬ r < x) u hb)
  refine ⟨z,hz,fun i hi => ?_,fun i hi => ?_⟩
  · by_contra! hn
    exact hn.not_ge (hx i (by simpa [z,mask,hn,hn.not_ge] using hi))
  · by_cases h : r < score u i
    · exact False.elim (h.not_ge (hx i (by simpa [z,mask,h,h.not_ge] using hi)))
    · exact hy i (by simpa [z,mask,h,le_of_not_gt h] using hi)

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem score_mix {t : ℝ} (he : ∀ c i, w c i = (1-t)*u c i + t*v c i)
    (a : Term C D n) : score w a = (1-t) * score u a + t * score v a := by
  simp only [score,weight,he,signed_mix,mul_sum,sum_add_distrib]

theorem Slack.mix [Infinite K] (h₁ : Slack n S f u r) (h₂ : Slack n S f v r) {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (he : ∀ c i, w c i = (1-t)*u c i + t*v c i) :
    Slack n S f w r := by
  obtain ⟨z,hz,hx,hy⟩ := h₁.joint h₂
  refine ⟨z,hz,fun a ha => ?_⟩
  rw [score_mix he]
  have hi := mul_le_mul_of_nonneg_left (hx a ha) (sub_nonneg.mpr hu)
  have hj := mul_le_mul_of_nonneg_left (hy a ha) ht
  linarith


end Powers

end Packed

end Holant.Channel.Filtration