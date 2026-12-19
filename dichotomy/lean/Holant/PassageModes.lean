import Holant.TorusCoding
import Holant.PassageMetric

/-! The centered weight space has a canonical inner product independent
of the orientation used to read its coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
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
variable {N} (r : N.Toral) {J : Type} (pin : (Σ v,I v) ≃ J × Bool)

open Change.Torus Holant.Cartan Finset

abbrev freq := System.frequency r.Q (N.rescaled r.c)

theorem freq_pos (p : Σ v,I v) (i : N.Kept p) : 0 < r.freq p i := by
  obtain ⟨x,hx⟩ := r.attained p.1 p.2 i
  rw [← hx]
  exact lt_of_lt_of_le (positive x)
    (Weight.point_le (letter (System.localQ r.Q p.1) (N.rescaled r.c p.1) p.2) _
      (fun y => (positive y).le) x)

theorem freq_sum (p : Σ v,I v) : ∑ i, r.freq p i = 1 := by
  rw [freq,System.frequency,Weight.total,prob_total _ _ (r.L.spot p.1).norm]

def masses (c : J) := System.distribution r.Q (N.rescaled r.c) r.a (pin.symm (c,false))

def rates (c : J) := System.pricesAt N.returnSet r.Q r.a (pin.symm (c,false))

def mode (c : J) := Weight.centered (r.rates pin c) (r.masses pin c)

theorem masses_first (c : J) :
    r.masses pin c = Weight.marginal (r.a (pin.symm (c,false))) (r.freq (pin.symm (c,false))) :=
  funext (Weight.combine _ _ _)

@[instance_reducible] def form (c : J) : Form (r.mode pin c) :=
  Weight.covariance (V := r.rates pin c) (p := r.masses pin c)
    (by rw [r.masses_first]; exact Weight.marginal_nonneg _ _ fun i => (r.freq_pos _ i).le)
    (by rw [r.masses_first]; exact Weight.faithful_marginal (r.freq_pos _))

variable {pin}
theorem masses_port (h : Aligned N.sides pin) (p : Σ v,I v) :
    r.masses pin (pin p).1 = Weight.marginal (r.a p) (r.freq p) := by
  rw [masses,h.at_port _ (r.frames.symmetric r.names) p]
  exact funext (Weight.combine _ _ _)

theorem rates_port (h : Aligned N.sides pin) (p : Σ v,I v) :
    r.rates pin (pin p).1 = Weight.onLabels (toral (N.returnSet p) (r.Q p)) (r.a p) :=
  h.at_port _ (r.frames.labels r.names) p

def coord (pin : (Σ v,I v) ≃ J × Bool) (p : Σ v,I v) :
    r.mode pin (pin p).1 →ₗ[ℝ] N.Kept p → ℝ where
  toFun x := x.val ∘ r.a p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (h : Aligned N.sides pin)
include h

theorem coord_mem (p : Σ v,I v) (x : r.mode pin (pin p).1) :
    r.coord pin p x ∈ toral (N.returnSet p) (r.Q p) := by
  have hm : x.val ∈ r.rates pin (pin p).1 := x.property.1
  rw [r.rates_port h] at hm
  exact hm.1

theorem coord_inj (p : Σ v,I v) : Function.Injective (r.coord pin p) := by
  intro x y he
  have hx : x.val ∈ r.rates pin (pin p).1 := x.property.1
  have hy : y.val ∈ r.rates pin (pin p).1 := y.property.1
  rw [r.rates_port h] at hx hy
  exact Subtype.ext (Weight.onLabels_inj hx hy (congrFun he))

theorem coord_mean (p : Σ v,I v) (x : r.mode pin (pin p).1) :
    ∑ i, r.freq p i * r.coord pin p x i = 0 := by
  have ht : ∑ d, r.masses pin (pin p).1 d * x.val d = 0 := x.property.2
  rw [r.masses_port h,← Weight.push] at ht
  exact ht

theorem coord_inner (p : Σ v,I v) (x y : r.mode pin (pin p).1) :
    (r.form pin (pin p).1).inner x y =
      ∑ i, r.freq p i * (r.coord pin p x i * r.coord pin p y i) := by
  change ∑ d, r.masses pin (pin p).1 d * (x.val d * y.val d) = _
  rw [r.masses_port h,← Weight.push]
  rfl

theorem coord_onto (p : Σ v,I v) (z : N.Kept p → ℝ)
    (hz : z ∈ toral (N.returnSet p) (r.Q p)) (h0 : ∑ i, r.freq p i * z i = 0) :
    ∃ x, r.coord pin p x = z := by
  obtain ⟨u,hu,he⟩ := (r.names.names p).factor hz
  have hv : u ∈ r.mode pin (pin p).1 := by
    constructor
    · rw [r.rates_port h]
      exact hu
    change ∑ d, r.masses pin (pin p).1 d * u d = 0
    rw [r.masses_port h,← Weight.push]
    simpa only [he] using h0
  exact ⟨⟨u,hv⟩,(funext he).symm⟩

end Toral
end Holant.Pauli.Sites
