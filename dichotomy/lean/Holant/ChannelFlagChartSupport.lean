import Holant.ChannelFlagChart

/-!
# Tuples in the rotated coordinates

A supported tuple is a whole label block on a vertex, so it can be
detected in any frame preserving the edge labels. Padding adds no tuples.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Channel.Filtration.Physical
open scoped Classical

variable {C W D : Type} {I : W → Type} [Fintype D] [DecidableEq D]
  [∀ u, Fintype (I u)] [∀ u,DecidableEq (I u)]
  {pin : (Σ u,I u) ≃ C × Bool} {p : C → D → D} {f : Input ℂ D I}

theorem supported_change {g : Group ℂ C D} (hg : Respects p g)
    (w : W) (t : I w → D) :
    Supported pin p (Many.Local.act pin g f) w t ↔ Supported pin p f w t := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact source_row (pin := pin) (f := f) hg hx
  rintro ⟨x,hx,rfl⟩
  have hy : Many.Local.act pin g⁻¹ (Many.Local.act pin g f) w x ≠ 0 := by
    rw [← act_mul,inv_mul_cancel,act_one]
    exact hx
  exact source_row hg.inv hy

end Holant.Channel.Filtration.Physical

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


namespace Data
variable {X : Input v.A D I} (d : Data v pin X) (r : d.sites.Toral)
    (c : W → ℂ) (u : Many.Group C D)


theorem row_iff (w : W) (x : Change.Config (Pauli.Local I d.sites.Kept w)) :
    Change.Torus.turn (Pauli.Torus.System.localQ r.Q w) (d.sites.rescaled r.c w) x ≠ 0 ↔
      d.sites.read r.Q w x ≠ 0 := by
  rw [Sites.rescaled,map_smul,Pi.smul_apply,smul_eq_mul,mul_ne_zero_iff]
  exact and_iff_right (r.hc w)

theorem chart_tuples (hc : ∀ w,c w ≠ 0) (hu : Physical.Respects (r.refined pin) u)
    (w : W) (t : I w → D) :
    Physical.Supported pin (r.refined pin) (Local.act pin u (d.chartInput r c)) w t ↔
      ∃ x, (r.P pin).tuple w x = t := by
  rw [Physical.supported_change hu]
  have he (x : r.tuples w) :
      Physical.kind pin (r.refined pin) w (d.sites.codeWord w x.val) =
        (r.P pin).tuple w x := funext fun i => r.refined_code d.aligned ⟨w,i⟩ (x.val i)
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,rfl,hx⟩ := d.sites.pad_ne (fun w => c w • d.sites.read r.Q w) hy
    let z : r.tuples w := ⟨x,(d.row_iff r w x).mpr (right_ne_zero_of_mul hx)⟩
    exact ⟨z,(he z).symm⟩
  rintro ⟨x,rfl⟩
  refine ⟨_,?_,he x⟩
  rw [chartInput,d.sites.pad_apply,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero (hc w) ((d.row_iff r w x.val).mp x.property)

end Data
end Holant.Many.Restart
