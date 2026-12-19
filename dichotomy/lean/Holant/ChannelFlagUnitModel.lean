import Holant.ChannelFlagChartSupport
import Holant.DescentUnit

/-!
# Local units and normalized models

Dividing the scalar of each tuple by its rational prime power leaves
a unit independent of the coordinates inside that tuple. Its residue
preserves the trace and stability tests of the normalized family.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Descent

open Finset Channel.Filtration Physical Weight
open scoped Classical
variable {k : Type} [Field k] {C W D : Type} {I A : W → Type}
  {v : Place k} {p : ℕ} {P : Pattern C D I A} {ℓ : C → D → D}
  {f a : Input ℂ D I} {h : Input v.A D I}

namespace Place

/-- Residue of the normalized unit factor, with totalized value zero
if the quotient does not belong to the valuation ring. -/
def unitAt (v : Place k) (p : ℕ) (z : ℂ) : k :=
  if h : z / power p (v.ord p z) ∈ v.A then v.reduce ⟨_,h⟩ else 0

theorem unitAt_eq {z : ℂ} (u : v.A)
    (h : z = power p (v.ord p z) * (u : ℂ)) : v.unitAt p z = v.reduce u := by
  have he : z / power p (v.ord p z) = (u : ℂ) := by
    rw [div_eq_iff (power_ne p _),mul_comm]
    exact h
  unfold unitAt
  rw [dite_eq_left (show z / power p (v.ord p z) ∈ v.A from he.symm ▸ u.property)]
  exact congrArg v.reduce (Subtype.ext he)

variable [CharP k p]

theorem unitAt_ne (v : Place k) (hp : p.Prime) {z : ℂ} (hn : z ≠ 0)
    (ha : IsAlgebraic ℚ z) : v.unitAt p z ≠ 0 := by
  obtain ⟨u,hu,he⟩ := (v.order hp hn ha).factor
  rwa [unitAt_eq u he]

theorem unitAt_prod (v : Place k) (hp : p.Prime) {J : Type} [Fintype J]
    (f : J → ℂ) (hn : ∀ j,f j ≠ 0) (ha : ∀ j,IsAlgebraic ℚ (f j)) :
    v.unitAt p (∏ j,f j) = ∏ j,v.unitAt p (f j) := by
  choose u _ he using fun j => (v.order hp (hn j) (ha j)).factor
  have hw : v.Has p (∏ j, f j) (∑ j, v.ord p (f j)) :=
    Has.prod fun j _ => v.order hp (hn j) (ha j)
  have h : ∏ j,f j = power p (v.ord p (∏ j,f j)) * ((∏ j,u j : v.A) : ℂ) := by
    rw [v.unique hp hw,power_sum,show ((∏ j,u j : v.A) : ℂ) = ∏ j,(u j : ℂ) from
      map_prod v.A.subtype u _,← prod_mul_distrib]
    exact prod_congr rfl fun j _ => he j
  rw [unitAt_eq _ h,map_prod]
  exact prod_congr rfl fun j _ => (unitAt_eq _ (he j)).symm

theorem unitAt_mul (v : Place k) (hp : p.Prime) {x y : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : IsAlgebraic ℚ x) (hb : IsAlgebraic ℚ y) :
    v.unitAt p (x*y) = v.unitAt p x * v.unitAt p y := by
  have ax := v.order hp hx ha
  have ay := v.order hp hy hb
  obtain ⟨a,_,ex⟩ := ax.factor
  obtain ⟨b,_,ey⟩ := ay.factor
  have h : x*y = power p (v.ord p (x*y)) * ((a*b : v.A) : ℂ) := by
    rw [v.unique hp (ax.mul ay),power_add]
    exact (congrArg₂ (· * ·) ex ey).trans (mul_mul_mul_comm _ _ _ _)
  rw [unitAt_eq _ h,unitAt_eq _ ex,unitAt_eq _ ey,map_mul]

end Place

def units (v : Place k) (p : ℕ) (a : Input ℂ D I) : Input k D I :=
  fun w t => v.unitAt p (a w t)

def costs (v : Place k) (p : ℕ) (P : Pattern C D I A) (a : Input ℂ D I)
    (x : Σ u, A u) : ℚ := v.ord p (a x.1 (P.tuple x.1 x.2))

theorem unit_model [CharP k p] (hp : p.Prime)
    (hz : ∀ w t,a w t ≠ 0) (ha : ∀ w t,∃ q,v.Has p (a w t) q)
    (hm : Multiple P.pin ℓ a (complexify v h) f)
    (hs : ∀ w t, Supported P.pin ℓ f w t ↔ ∃ x, P.tuple w x = t)
    (hr : ∀ w t, Supported P.pin ℓ (complexify v h) w t →
      Supported P.pin ℓ (reduce v h) w t) :
    ∃ g, Model v p P ℓ (costs v p P a) f g ∧
      (∀ w t,units v p a w t ≠ 0) ∧ Multiple P.pin ℓ (units v p a) (reduce v h) (reduce v g) := by
  have hq (w) (t : I w → D) : v.Has p (a w t) (v.ord p (a w t)) := by
    obtain ⟨q,h⟩ := ha w t
    rwa [v.unique hp h]
  choose z hn he using fun w t => (hq w t).factor
  let g : Input v.A D I := fun w r => z w (kind P.pin ℓ w r) * h w r
  let b : Input k D I := fun w t => v.reduce (z w t)
  have hg : Multiple P.pin ℓ b (reduce v h) (reduce v g) :=
    fun _ _ => map_mul _ _ _
  have hf (w) (r : I w → D) : f w r ≠ 0 ↔ h w r ≠ 0 := by
    rw [hm,mul_ne_zero_iff,and_iff_right (hz w _)]
    exact not_congr ⟨fun h₀ => Subtype.ext h₀,fun h₀ => by simp [complexify,h₀]⟩
  have hb : units v p a = b := funext fun w => funext fun t => Place.unitAt_eq _ (he w t)
  rw [hb]
  refine ⟨g,⟨?_,?_⟩,hn,hg⟩
  · intro w t
    rw [← hs]
    constructor
    · rintro ⟨r,hr,rfl⟩
      rw [hg] at hr
      exact ⟨r,(hf _ _).mpr (fun h₀ => right_ne_zero_of_mul hr (by simp [reduce,h₀])),rfl⟩
    rintro ⟨r,hr',rfl⟩
    obtain ⟨u,hu,hu'⟩ := hr w _ ⟨r,fun e => (hf _ _).mp hr' (Subtype.ext e),rfl⟩
    exact ⟨u,by rw [hg]; exact mul_ne_zero (hn _ _) hu,hu'⟩
  intro w r
  by_cases h₀ : f w r = 0
  · have ht := not_ne_iff.mp ((not_congr (hf w r)).mp (not_ne_iff.mpr h₀))
    exact Or.inl ⟨by simp only [g,ht,mul_zero],h₀⟩
  obtain ⟨x,hx⟩ := (hs w _).mp ⟨r,h₀,rfl⟩
  refine Or.inr ⟨x,hx.symm,?_⟩
  unfold g
  rw [hm,he,costs,← hx,mul_assoc]
  rfl

end Holant.Descent
