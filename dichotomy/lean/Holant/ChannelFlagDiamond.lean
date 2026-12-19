import Holant.ChannelFlagBruhat
import Mathlib.Logic.Relation

/-!
# Confluence of weight limits

Every pair of one-step limits has a common one-step successor.
A common frame turns the two limits into restrictions to two
coordinate sets. The restrictions commute. This proves uniqueness
up to the orbit without invariant generation or a choice of metric.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]


open Physical (Group)

def Step (f h : Tensor K C D) :=
  ∃ (g : Group K C D) (w : C → D → ℝ),
    Safe (act g f) w ∧ grade (act g f) w = h

abbrev Below (f h : Tensor K C D) := Relation.ReflTransGen Step f h

variable {f a b t : Tensor K C D} {w : C → D → ℝ}

theorem step_grade (h : Safe f w) : Step f (grade f w) :=
  ⟨1,w,by rw [act_one]; exact h,by rw [act_one]⟩

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem grade_comm (f : Tensor K C D) (z w : C → D → ℝ) :
    grade (grade f z) w = grade (grade f w) z := by
  funext x
  by_cases h : weight z x = 0 <;> simp [grade,h]

theorem orbit_step (h : Orbit f a) : Step f a := by
  obtain ⟨g,rfl⟩ := h
  have hf : Fixed (act g f) 0 := by
    intro x _
    exact sum_eq_zero fun i _ => by cases i.2 <;> simp [signed]
  exact ⟨g,0,hf.safe,hf.grade_eq⟩

theorem diamond (h₁ : Step f a) (h₂ : Step f b) : ∃ u, Step a u ∧ Step b u := by
  obtain ⟨g,z,hz,rfl⟩ := h₁
  obtain ⟨h,w,hw,rfl⟩ := h₂
  obtain ⟨v,l,r,he,hl,hr⟩ := reduce_pair z w (h*g⁻¹)
  have e : h = l * r * g := by rw [← he,inv_mul_cancel_right]
  rw [e,act_mul,act_mul] at hw ⊢
  let F := act r (act g f)
  have hz₀ : Safe F z := hr.safe hz
  have hv₀ : Safe F v := hl.safe_iff.mp hw
  have eq : act hl.core⁻¹ (grade (act l F) w) = grade F v := by
    rw [hl.initial hv₀,← act_mul,inv_mul_cancel,act_one]
  refine ⟨grade (grade F z) v,⟨hr.core,v,?_,?_⟩,⟨hl.core⁻¹,z,?_,?_⟩⟩
  · rw [← hr.initial hz]
    exact hv₀.restrict _
  · rw [← hr.initial hz]
  · rw [eq]
    exact hz₀.restrict _
  · rw [eq,grade_comm]

theorem confluent (h₁ : Below f a) (h₂ : Below f b) : ∃ u, Below a u ∧ Below b u := by
  apply Relation.church_rosser _ h₁ h₂
  intro _ _ _ h k
  obtain ⟨u,hu,hv⟩ := diamond h k
  exact ⟨u,.single hu,.single hv⟩

theorem Closed.below (h : Closed f) (e : Below f a) : Orbit f a := by
  induction e with
  | refl => exact Orbit.refl _
  | tail _ ha ih =>
    obtain ⟨g,rfl⟩ := ih
    obtain ⟨t,w,hw,rfl⟩ := ha
    rw [← act_mul] at hw ⊢
    exact h _ _ hw

theorem unique (h₁ : Below f a) (h₂ : Below f b) (ha : Closed a) (hb : Closed b) : Orbit a b := by
  obtain ⟨u,e,d⟩ := confluent h₁ h₂
  exact (ha.below e).trans (hb.below d).symm

theorem compare (hf : Below f t) (hg : Below b t) (hu : Below f a)
    (ha : Closed a) (hb : Closed b) : Orbit a b := by
  obtain ⟨u,e,d⟩ := confluent hu hf
  exact (ha.below e).trans (hb.below (hg.trans d)).symm


end Packed

end Holant.Channel.Filtration