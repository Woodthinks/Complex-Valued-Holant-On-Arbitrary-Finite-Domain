import Holant.ChannelFlagFrozen

/-!
# Compatible positive masses on the total weight blocks

A support consists of weight tuples admitting at least one nonzero
entry. The balance identity is equality of the two edge marginals,
expressed against every real function on the labels.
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


def Supported (f : Input K D I) (v : W) (t : I v → D) : Prop :=
  ∃ r, f v r ≠ 0 ∧ kind pin p v r = t

structure MatchedFlow (f : Input K D I) where
  mass : ∀ v, (I v → D) → ℝ
  nonneg : ∀ v t, 0 ≤ mass v t
  positive : ∀ v t, 0 < mass v t ↔ Supported pin p f v t
  total : ∀ v, ∑ t, mass v t = 1
  balance : ∀ z : C → D → ℝ, ∑ v, ∑ t, mass v t * degree pin z v t = 0

omit [Fintype W] [Fintype C] in
theorem support_act {f : Input K D I} {g : Group K C D} (hg : Respects p g)
    {v : W} {r : I v → D} (h : Many.Local.act pin g f v r ≠ 0) :
    Supported pin p f v (kind pin p v r) := by
  obtain ⟨s,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨s,right_ne_zero_of_mul hs,funext fun i => ?_⟩
  have hn : Fiber.entry (g (edge pin v i)) (dual pin v i) (r i) (s i) ≠ 0 :=
    fun e => hs (mul_eq_zero_of_left (prod_eq_zero (mem_univ i) e) _)
  cases h₀ : dual pin v i
  · rw [h₀] at hn
    exact ((hg _).1 _ _ hn).symm
  · rw [h₀] at hn
    exact (hg _).2 _ _ hn

omit [Fintype W] [Fintype C] in
theorem support_down {f : Input K D I} {g : Group K C D} (hg : Respects p g)
    {v : W} {t : I v → D} (h : Supported pin p (Many.Local.act pin g f) v t) :
    Supported pin p f v t := by
  obtain ⟨r,hr,rfl⟩ := h
  exact support_act pin p hg hr


end Physical

end Holant.Channel.Filtration