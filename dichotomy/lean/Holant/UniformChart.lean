import Holant.UniformBlocks

/-! Vertex factors in a packed representative may be distributed arbitrarily.
The support test and uniformity of each joint block survive this change. -/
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
variable {N} (r : N.Toral) {J : Type} (pin : (Σ v,I v) ≃ J × Bool)

open Change.Torus Holant.Cartan Finset

open Channel.Filtration
variable {pin} (h : Aligned N.sides pin)


open Channel.Filtration.Local

theorem rescaled_chart (c : V → ℂ) (v : V) :
    N.pad (fun u => c u • N.read r.Q u) v = (c v / r.c v) • r.evaluatedInput v := by
  funext x
  by_cases hx : ∃ y, N.codeWord v y = x
  · obtain ⟨y,rfl⟩ := hx
    rw [evaluatedInput,N.pad_apply,Pi.smul_apply,Pi.smul_apply,N.pad_apply,rescaled,map_smul,Pi.smul_apply,← mul_smul,div_mul_cancel₀ _ (r.hc v)]
    rfl
  simp [evaluatedInput,pad,hx]

include h
theorem determined_chart (c : V → ℂ) (v : V) :
    Determined (r.labelsAt pin v) (N.pad (fun u => c u • N.read r.Q u) v) :=
  fun i x y hx hy => r.determined h v i x y (r.contained c v x hx) (r.contained c v y hy)

theorem uniform_chart [DecidableEq D] (H : Physical S) (c : V → ℂ) (v : V) (t : I v → D) :
    Uniform (r.labelsAt pin v)
      (part (r.labelsAt pin v) t (N.pad (fun u => c u • N.read r.Q u) v)) := by
  rw [r.rescaled_chart]
  convert (r.uniform h H v t).rescale (c v / r.c v) using 1
  funext x
  simp [part,mul_ite]

end Toral
end Holant.Pauli.Sites
