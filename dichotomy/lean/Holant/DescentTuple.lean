import Holant.ChannelFlagRegular

/-! A scalar depending on the entire tuple of block labels commutes with every
block-preserving change of frame. Semistability permits zero scalars. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Physical
open Finset
open scoped Classical
variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {pin : (Σ v, I v) ≃ C × Bool} {p : C → D → D}
  {f d a : Input K D I}

def Multiple (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)
    (a f d : Input K D I) := ∀ u r, d u r = a u (kind pin p u r) * f u r

theorem Multiple.act (h : Multiple pin p a f d) {g : Group K C D} (hg : Respects p g) :
    Multiple pin p a (Many.Local.act pin g f) (Many.Local.act pin g d) := by
  intro u r
  rw [Many.Local.act,Many.Local.act,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [h,mul_left_comm]
  let t := ∏ i, Fiber.entry (g (edge pin u i)) (dual pin u i) (r i) (s i)
  by_cases e : t = 0
  · change _ * (t * _) = _ * (t * _)
    rw [e,zero_mul,mul_zero,mul_zero]
  have eq : kind pin p u s = kind pin p u r := by
    funext i
    have hn : Fiber.entry (g (edge pin u i)) (dual pin u i) (r i) (s i) ≠ 0 :=
      fun eq => e (prod_eq_zero (mem_univ i) eq)
    cases h₀ : dual pin u i
    · rw [h₀] at hn
      exact ((hg _).1 _ _ hn).symm
    rw [h₀] at hn
    exact (hg _).2 _ _ hn
  rw [eq]

theorem Semistable.multiple (hf : Semistable pin p f) (h : Multiple pin p a f d) :
    Semistable pin p d := by
  rintro g hg w hw u _ ⟨r,hr,rfl⟩
  rw [h] at hr
  obtain ⟨s,he,hs,hd⟩ := hf g hg w hw u _ ⟨r,right_ne_zero_of_mul hr,rfl⟩
  refine ⟨s,he,?_,hd⟩
  rw [h.act hg,he]
  exact mul_ne_zero (left_ne_zero_of_mul hr) hs

theorem TraceSplits.multiple (hf : TraceSplits pin p f) (h : Multiple pin p a f d)
    (ha : ∀ u t, a u t ≠ 0) : TraceSplits pin p d := by
  intro g hg w hw hd
  have hs : Safe pin (Many.Local.act pin g f) w := by
    intro u r hr
    apply hd
    rw [h.act hg]
    exact mul_ne_zero (ha _ _) hr
  obtain ⟨b,hb,ht,he⟩ := hf g hg w hw hs
  refine ⟨b,hb,ht,fun u r hr => he u r ?_⟩
  rw [(h.act hg).act hb] at hr
  exact right_ne_zero_of_mul hr

end Holant.Channel.Filtration.Physical
