import Holant.UniformLabels
import Holant.UniformFilter
import Holant.UniformPadding
import Holant.UniformTwist

/-! Uniform marginals on each total weight tuple. The coefficient
comparison uses all label directions at once. -/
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

open Channel.Filtration.Local
variable {pin} (h : Aligned N.sides pin)

variable {v : V}

def angles (w : Directions (r.localDirections v)) (i : I v) := (w i).val ∘ r.a ⟨v,i⟩

def output (w : Directions (r.localDirections v)) :=
  filtered (System.localQ r.Q v) (N.rescaled r.c v) (r.angles w)

theorem output_read (w : Directions (r.localDirections v)) (x : Config (Local I N.Kept v)) :
    turn (System.localQ r.Q v) (r.output w) x =
      (Real.exp (1/2 * ∑ i, (w i).val (r.a ⟨v,i⟩ (x i))) : ℂ) *
        turn (System.localQ r.Q v) (N.rescaled r.c v) x :=
  filtered_apply _ _ _ _

include h in
theorem tint_eq (w : Directions (r.localDirections v)) :
    tint (r.labelsAt pin v) (r.evaluatedInput v) w =
      kron (fun i => N.codeMatrix ⟨v,i⟩) *ᵥ turn (System.localQ r.Q v) (r.output w) := by
  funext t
  by_cases ht : ∃ x, N.codeWord v x = t
  · obtain ⟨x,rfl⟩ := ht
    rw [tint,evaluatedInput,N.pad_apply,Matrix.mulVec,dotProduct]
    simp only [N.code_kron,(N.codeWord v).injective.eq_iff,ite_mul,one_mul,zero_mul,
      Fintype.sum_ite_eq',r.output_read]
    have e (i) : r.labelsAt pin v i (N.codeWord v x i) = r.a ⟨v,i⟩ (x i) :=
      r.refined_code h _ _
    simp only [e]
  rw [tint,evaluatedInput,pad,dite_eq_right ht,mul_zero,Matrix.mulVec,dotProduct]
  exact (sum_eq_zero fun x _ => by rw [N.code_kron,ite_eq_right (fun e => ht ⟨x,e⟩),zero_mul]).symm

variable [DecidableEq D] (H : Physical S)
include H
theorem output_available (w : Directions (r.localDirections v)) :
    Included (N.P v) S (N.maps v) (r.output w) :=
  ((N.included v).scale (r.c v)).tilted H (r.L.spot v) (System.localQ r.Q v)
    (r.angles w) (fun i => (w i).property)

theorem output_log (w : Directions (r.localDirections v)) (i : I v) :
    ∃ z ∈ toral (N.returnSet ⟨v,i⟩) (r.Q ⟨v,i⟩),
      Mixing.realRotate (r.Q ⟨v,i⟩) (Real.exp ∘ z) =
        reduced (r.output w) (Change.Bundle.one _ i) := by
  have ha := r.output_available H w
  apply (r.frames.1 v).log_density
  · intro x hx
    rw [r.output_read] at hx
    exact right_ne_zero_of_mul hx
  · exact filtered_full _ _ _ i ((r.L.spot v).full i)
  exact ha.marginal (Assembly.single (N.P v) i) (Along.single (N.maps v) ha.iso i)

include h
theorem uniform_tint (w : Directions (r.localDirections v)) :
    Uniform (r.labelsAt pin v) (tint (r.labelsAt pin v) (r.evaluatedInput v) w) := by
  rw [r.tint_eq h]
  apply r.padded_uniform h
  intro i
  obtain ⟨z,hz,he⟩ := r.output_log H w i
  exact ⟨z,hz,read_density _ _ _ _ he⟩

theorem uniform (v : V) (t : I v → D) :
    Uniform (r.labelsAt pin v) (part (r.labelsAt pin v) t (r.evaluatedInput v)) :=
  Uniform.section_of_tints (r.distinct v) (r.determined h v) (r.uniform_tint h H) t

end Toral
end Holant.Pauli.Sites
