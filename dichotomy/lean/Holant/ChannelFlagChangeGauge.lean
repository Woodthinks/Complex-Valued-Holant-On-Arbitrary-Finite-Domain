import Holant.ChannelFlagProjectChange

/-!
# Stability of the occupied coordinate set

A change of basis respecting the refined labels preserves each active
coordinate space, including when the ambient dimension exceeds the
support dimension on just one edge. The same bound serves every such
choice of coordinates for the projected model.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Channel.Mixing Channel.Corners Gauge 
open Channel (powerAt)
open Channel.Filtration
open Channel.Filtration.Physical (Input edge)

variable {W : Type} {I : W → Type} {pin : (Σ v, I v) ≃ C × Bool}
  {k : Type} [Field k] {v : Descent.Place k}


variable [Fintype W] [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  [Nonempty D]

open Pauli.Torus

namespace Data

variable {X : Input v.A D I} (d : Data v pin X) (r : d.sites.Toral)
    (c : W → ℂ) (u : Many.Group C D)

theorem chart_support (w : W) (t : I w → D) (h : d.chartInput r c w t ≠ 0) (i : I w) :
    t i ∈ Set.range (d.sites.code ⟨w,i⟩) := by
  obtain ⟨x,rfl,_⟩ := d.sites.pad_ne (fun u => c u • d.sites.read r.Q u) h
  exact ⟨x i,rfl⟩

theorem change_code (hu : Physical.Respects (r.refined pin) u)
    (w : W) (t : I w → D) (h : Local.act pin u (d.chartInput r c) w t ≠ 0) :
    ∃ x, d.sites.codeWord w x = t := by
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have he (i : I w) : t i ∈ Set.range (d.sites.code ⟨w,i⟩) := by
    let p := Sigma.mk w i
    have hh : Fiber.entry (u (pin p).1) (pin p).2 (t i) (y i) ≠ 0 :=
      fun hz => left_ne_zero_of_mul hy (prod_eq_zero (mem_univ i) hz)
    have hl : r.refined pin (pin p).1 (t i) = r.refined pin (pin p).1 (y i) := by
      cases he : (pin p).2 <;> rw [he] at hh
      · exact (hu _).1 _ _ hh
      exact ((hu _).2 _ _ hh).symm
    obtain ⟨x,hx⟩ := d.chart_support r c w y (right_ne_zero_of_mul hy) i
    by_contra hn
    exact r.refined_notin d.aligned p hn ⟨x,by rw [← r.refined_code d.aligned p,hx,hl]⟩
  choose x hx using he
  exact ⟨x,funext hx⟩

theorem change_occupied (hu : Physical.Respects (r.refined pin) u) :
    Descent.size pin (Local.act pin u (d.chartInput r c)) ≤ Descent.size pin X := by
  let f := Local.act pin u (d.chartInput r c)
  let g := fun w x => f w (d.sites.codeWord w x)
  have e : f = d.sites.pad g := by
    funext w t
    by_cases hx : ∃ x, d.sites.codeWord w x = t
    · obtain ⟨x,rfl⟩ := hx
      exact (d.sites.pad_apply g _ _).symm
    have hf : f w t = 0 := Classical.byContradiction fun he => hx (d.change_code r c u hu w t he)
    rw [hf,Sites.pad,dite_eq_right hx]
  exact (congrArg (Descent.size pin) e).le.trans (d.pad_occupied _)

theorem change_specializes (hc : ∏ w,c w = d.form.scale) :
    Packed.Specializes (Physical.pack pin (Descent.complexify v X))
      (Physical.pack pin (Local.act pin u (d.chartInput r c))) :=
  (d.specializes r.Q r.frames.2 c hc).trans (Packed.Orbit.near ⟨u,(Physical.pack_act _ _ _).symm⟩)

end Data

end Holant.Many.Restart