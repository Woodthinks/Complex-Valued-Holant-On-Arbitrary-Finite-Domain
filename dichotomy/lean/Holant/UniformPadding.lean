import Holant.UniformDetermined
import Holant.ChannelFlagLocalAxis

/-! Extending a diagonal density by zero across the complement of the
active support. The spare label keeps this a scalar on every block. -/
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


variable {pin} (h : Aligned N.sides pin)

variable [DecidableEq D]
include h in
theorem pad_diagonal (p : Σ v,I v) (z : N.Kept p → ℝ)
    (hz : z ∈ toral (N.returnSet p) (r.Q p)) :
    ∃ b : D → ℂ,
      Channel.expand (N.codeMatrix p) (Matrix.diagonal fun i => (Real.exp (z i) : ℂ)) =
      Matrix.diagonal (b ∘ r.refined pin (pin p).1) := by
  obtain ⟨u,_,he⟩ := (r.names.names p).factor hz
  let b (d : D) := if d ∈ Set.range (r.a p) then (Real.exp (u d) : ℂ) else 0
  refine ⟨b,?_⟩
  ext d e
  rw [Channel.expand,Matrix.mul_apply]
  by_cases hd : d ∈ Set.range (N.code p)
  · obtain ⟨i,rfl⟩ := hd
    rw [sum_eq_single_of_mem i (mem_univ _),Matrix.mul_diagonal,
      Matrix.conjTranspose_apply,Matrix.diagonal_apply,Function.comp_apply,r.refined_code h,he]
    · simp only [b,Set.mem_range_self,ite_true,codeMatrix,Matrix.of_apply,one_mul]
      split <;> simp
    intro j _ hj
    simp [Matrix.mul_diagonal,codeMatrix,hj]
  rw [Matrix.diagonal_apply,Function.comp_apply,show b _ = 0 from ite_eq_right
    (r.refined_notin h p hd),ite_self]
  exact sum_eq_zero fun i _ => by
    have hi : N.code p i ≠ d := fun h => hd ⟨i,h⟩
    simp [Matrix.mul_diagonal,codeMatrix,hi]

open Channel.Filtration.Local
include h in
theorem padded_uniform {v : V} (f : Config (Local I N.Kept v) → ℂ)
    (hz : ∀ i, ∃ z ∈ toral (N.returnSet ⟨v,i⟩) (r.Q ⟨v,i⟩),
      reduced f (Change.Bundle.one _ i) = Matrix.diagonal fun j => (Real.exp (z j) : ℂ)) :
    Uniform (r.labelsAt pin v) (kron (fun i => N.codeMatrix ⟨v,i⟩) *ᵥ f) := by
  choose z hm he using hz
  choose b hb using fun i => r.pad_diagonal h ⟨v,i⟩ (z i) (hm i)
  apply uniform_of_diagonal b
  intro i
  rw [focus,reduced_expand _ (fun j => N.code_iso ⟨v,j⟩),he]
  exact hb i

end Toral
end Holant.Pauli.Sites
