import Holant.UniformChart
import Holant.EmpiricalFrames
import Holant.EmpiricalValues
import Holant.ChannelFlagChangeGauge

/-! The fitted array and the initial normal chart differ by one
nonzero scalar on each weight tuple. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge
open Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] (N : Sites S I (fun _ => D))

namespace Toral
open Holant.Cartan.Network
variable {N} (r : N.Toral) (pin : (Σ v,I v) ≃ C × Bool)

open Change.Torus Holant.Cartan Finset


open Channel.Filtration.Local

variable {v : V}


variable (w t : ∀ v, Directions (r.localDirections v)) (c : V → ℂ)

def chartFactor (v : V) (y : I v → D) :=
  (c v / r.c v) / r.multiplier (w v) (t v) y

theorem chartFactor_ne (hc : ∀ x,c x ≠ 0) (v : V) (y : I v → D) :
    r.chartFactor w t c v y ≠ 0 :=
  div_ne_zero (div_ne_zero (hc v) (r.hc v)) (r.multiplier_ne _ _ _)

open Channel.Filtration.Physical (Multiple kind)
variable {pin} (h : Aligned N.sides pin)
include h

theorem weighted_chart :
    Multiple pin (r.refined pin) (r.chartFactor w t c) (N.pad (r.coordinatesAt w t))
      (N.pad (fun u => c u • N.read r.Q u)) := by
  intro v x
  rw [r.rescaled_chart,Pi.smul_apply]
  by_cases hx : ∃ y, N.codeWord v y = x
  · obtain ⟨y,rfl⟩ := hx
    have he : kind pin (r.refined pin) v (N.codeWord v y) = fun i => r.a ⟨v,i⟩ (y i) :=
      funext fun i => r.refined_code h _ _
    rw [he,evaluatedInput,N.pad_apply,N.pad_apply,coordinatesAt,r.read_phased,
      chartFactor,← mul_assoc,div_mul_cancel₀ _ (r.multiplier_ne _ _ _)]
    rfl
  simp [evaluatedInput,pad,hx]

theorem paired_chart [DecidableEq D] {u : Many.Group C D} (hu : Channel.Filtration.Physical.Respects (r.refined pin) u) :
    Multiple pin (r.refined pin) (r.chartFactor w t c)
      (Many.Local.act pin u (N.pad (r.coordinatesAt w t)))
      (Many.Local.act pin u (N.pad (fun s => c s • N.read r.Q s))) :=
  (r.weighted_chart w t c h).act hu

end Toral
end Holant.Pauli.Sites
