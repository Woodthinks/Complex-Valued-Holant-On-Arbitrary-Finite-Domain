import Holant.ChannelFlagBruhat
import Holant.ChannelFlagElimination

/-!
# From block terminality to all gradings over the same field

Place the stabilizing and moving filtrations in one apartment. The
degree-zero block part is subject to the terminal test. Decompose the
remaining unitriangular change into a lowering and a raising part.
The raising part starts at weight zero and ends at nonpositive weight,
so its image still has weight zero. This proves orbit membership of
the full initial form by explicit changes of coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]


open Physical (Group)
open Triangular

variable {p : C → D → D} {f : Tensor K C D} {g : Group K C D} {z w : C → D → ℝ}

omit [Fintype C] [DecidableEq C] in
theorem Filtered.blocks (h : Filtered z z g) (hz : Physical.Separates p z) :
    Physical.Respects p h.core := by
  intro c
  exact ⟨fun i j e => (hz c i j).mp (cut_same e),fun i j e => (hz c i j).mp (cut_same e)⟩

omit [Fintype C] [DecidableEq C] in
theorem Filtered.split (h : Filtered z z g) (w : C → D → ℝ) :
    ∃ a b : Group K C D, g = a * b * h.core ∧ Filtered w w a ∧ Filtered (-w) (-w) b := by
  choose a b e using fun c => (h c).split (w c)
  exact ⟨a,b,funext (fun c => (e c).1),fun c => (e c).2.1,fun c => (e c).2.2⟩

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem weight_neg (w : C → D → ℝ) (x : Word C D) : weight (-w) x = -weight w x := by
  unfold weight
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  cases a.2 <;> simp [signed]

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem Fixed.neg (h : Fixed f w) : Fixed f (-w) := by
  intro x hx
  rw [weight_neg,h x hx,neg_zero]

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem Fixed.of_opposite (a : Safe f w) (b : Safe f (-w)) : Fixed f w := by
  intro x hx
  have h := b _ hx
  rw [weight_neg,neg_nonpos] at h
  exact (a x hx).antisymm h

theorem orbit_filtered (h : Filtered z z g) (hf : Fixed f z)
    (hz : Physical.Separates p z) (ht : Terminal p f) (hs : Safe (act g f) w) :
    Orbit f (grade (act g f) w) := by
  have h₀ := hs.restrict z
  rw [h.initial hf.safe,hf.grade_eq] at h₀
  have hfixed := (ht h.core (h.blocks hz) w h₀).2
  obtain ⟨a,b,e,ha,hb⟩ := h.split w
  have he : act g f = act a (act b (act h.core f)) := by
    exact (congrArg (fun q => act q f) e).trans (by rw [act_mul,act_mul])
  rw [he] at hs ⊢
  have hk := ha.safe_iff.mp hs
  have hr := Fixed.of_opposite hk (hb.safe hfixed.neg.safe)
  rw [ha.initial hk,hr.grade_eq]
  exact ⟨ha.core * (b * h.core),by rw [act_mul,act_mul]⟩

theorem closed_of_terminal (h : Graded p f) (ht : Terminal p f) : Closed f := by
  obtain ⟨z,hz,hf⟩ := h
  intro g w hs
  obtain ⟨v,l,r,e,hl,hr⟩ := reduce_pair z w g
  rw [e,act_mul] at hs ⊢
  have h₁ := hl.safe_iff.mp hs
  rw [hl.initial h₁]
  exact (orbit_filtered hr hf hz ht h₁).trans ⟨hl.core,rfl⟩

theorem closed_zero : Closed (0 : Tensor K C D) := by
  intro g w _
  refine ⟨1,?_⟩
  rw [act_one,acts_zero]
  funext x
  simp [grade]


end Packed

end Holant.Channel.Filtration