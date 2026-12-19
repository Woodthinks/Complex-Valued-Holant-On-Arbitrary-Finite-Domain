import Holant.QuadraticFourier
import Mathlib.Tactic.Abel

/-!
# Translation ratios of quadratic weights

A nonzero translation ratio is multiplicative on affine triples of
points in the support. This formulation requires neither a chosen origin
nor a nonzero function. It is stable under products and linear pullback.
-/

set_option autoImplicit false
namespace Holant.Oracle.Polar
open Quadratic

variable {G H K : Type} [AddCommGroup G] [AddCommGroup H] [Field K]

def ratio (f : G → K) (d x : G) := f (x+d) / f x

structure Regular (f : G → K) : Prop where
  move : ∀ {x y d}, f x ≠ 0 → f (x+d) ≠ 0 → f y ≠ 0 → f (y+d) ≠ 0
  law : ∀ d x y z, f x ≠ 0 → f y ≠ 0 → f z ≠ 0 →
    ratio f d (x-y+z) * ratio f d y = ratio f d x * ratio f d z

namespace Regular
variable {f : G → K} (h : Regular f)

include h in
theorem stable {x y z : G} (hx : f x ≠ 0) (hy : f y ≠ 0) (hz : f z ≠ 0) :
    f (x-y+z) ≠ 0 := by
  have a := h.move (d := x-y) hy (by rwa [add_sub_cancel]) hz
  rwa [add_comm z] at a

include h in
theorem parallel {x y : G} (d : G) (hx : f x ≠ 0) (hy : f y ≠ 0) :
    f (x+d) ≠ 0 ↔ f (y+d) ≠ 0 :=
  ⟨fun ha => h.move hx ha hy,fun hb => h.move hy hb hx⟩

include h in
theorem zero {x d : G} (hx : f x ≠ 0) (hd : f (x+d) ≠ 0) {y : G} (hy : f y = 0) :
    f (y+d) = 0 := by
  by_contra e
  exact h.move (d := -d) hd (by simpa using hx) e (by simpa using hy)

theorem of_chart {a : G} (ha : Chart f a) : Regular f := by
  have t (d x : G) (hx : f x ≠ 0) (he : f (x+d) ≠ 0) : Ratio f d := by
    have p := ha.H.sub_mem ((ha.live_iff _).mp he) ((ha.live_iff _).mp hx)
    rw [show x+d-a-(x-a)=d by abel] at p
    exact ha.shift d p
  constructor
  · intro x y d hx he hy
    obtain ⟨c,w,hc,hw,_,g⟩ := t d x hx he
    rw [g]
    exact mul_ne_zero (mul_ne_zero hc (hw y)) hy
  · intro d x y z hx hy hz
    by_cases p : f (y+d) = 0
    · have e : f (x+d) = 0 := by
        by_contra ne
        obtain ⟨c,w,hc,hw,_,g⟩ := t d x hx ne
        exact mul_ne_zero (mul_ne_zero hc (hw y)) hy ((g y).symm.trans p)
      simp [ratio,p,e]
    obtain ⟨c,w,hc,hw,add,g⟩ := t d y hy p
    have hm : f (x-y+z) ≠ 0 := by
      obtain ⟨v,k,hv,hk,_,r⟩ := t (x-y) y hy (by rwa [add_sub_cancel])
      rw [add_comm,r]
      exact mul_ne_zero (mul_ne_zero hv (hk z)) hz
    have e (u) (hu : f u ≠ 0) : ratio f d u = c * w u := by
      rw [ratio,g,mul_div_cancel_right₀ _ hu]
    rw [e _ hm,e _ hy,e _ hx,e _ hz]
    have v : w (x-y+z) * w y = w x * w z := by
      rw [← add,← add,show x-y+z+y=x+z by abel]
    rw [mul_mul_mul_comm c _ c,mul_mul_mul_comm c (w x) c,v]

include h in
theorem pull (P : H →+ G) : Regular (fun x => f (P x)) where
  move := by
    intro x y d hx hd hy
    simp only [map_add] at hd ⊢
    exact h.move hx hd hy
  law := by
    intro d x y z hx hy hz
    simpa only [ratio,map_add,map_sub] using h.law (P d) _ _ _ hx hy hz

theorem product {I : Type} [Fintype I] {a : I → G → K} (ha : ∀ i, Regular (a i)) :
    Regular (fun x => ∏ i, a i x) := by
  have ne {x} (hx : (∏ i, a i x) ≠ 0) (i : I) : a i x ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ _)
  constructor
  · intro x y d hx hd hy
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (ha i).move (ne hx i) (ne hd i) (ne hy i))
  · intro d x y z hx hy hz
    simp only [ratio,← Finset.prod_div_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => (ha i).law d x y z (ne hx i) (ne hy i) (ne hz i))

end Regular
end Holant.Oracle.Polar
