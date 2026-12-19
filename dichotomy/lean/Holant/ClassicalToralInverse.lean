import Holant.ClassicalToralCorrection

/-!
# Realization of the corrected tilt by physical powers

The matrix identity holds before any classical label is selected.
Consequently it holds simultaneously for all tuples.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli
namespace Sites.Toral

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Holant.Pauli.Torus Channel.Filtration.Local
open scoped MatrixOrder ComplexOrder Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (r : N.Toral)
  {v : V} (w z : Directions (r.localDirections v))

theorem output_adjust :
    r.output (r.adjust w z) =
      kron (fun i : I v => Mixing.realRotate (r.Q ⟨v,i⟩)
        (fun x => Real.exp (-(1/4) * (z i).val (r.a ⟨v,i⟩ x)))) *ᵥ r.output w := by
  let Q := System.localQ r.Q v
  let a := fun (i : I v) x => Real.exp (-(1/4) * (z i).val (r.a ⟨v,i⟩ x))
  have hi : Function.Injective (Change.Torus.turn Q) := by
    intro x y e
    rw [← Change.Torus.back Q x,e,Change.Torus.back]
  apply hi
  funext x
  change Change.Torus.turn Q _ x = Change.Torus.turn Q
    (kron (fun i => Mixing.realRotate (Q i) (a i)) *ᵥ r.output w) x
  rw [Change.Torus.amplitude, r.output_read, r.output_read, ← mul_assoc, ← Complex.ofReal_mul]
  have he : (∏ i, a i (x i)) = Real.exp (∑ i, -(1/4) * (z i).val (r.a ⟨v,i⟩ (x i))) :=
    (Real.exp_sum _ _).symm
  rw [he, ← Real.exp_add]
  suffices h : (1/2 : ℝ) * ∑ i, ((r.adjust w z) i).val (r.a ⟨v,i⟩ (x i)) =
      (∑ i, -(1/4) * (z i).val (r.a ⟨v,i⟩ (x i))) +
      1/2 * ∑ i, (w i).val (r.a ⟨v,i⟩ (x i)) by rw [h]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change 1/2 * ((w i).val _ - 1/2 * (z i).val _) = _
  ring

variable [DecidableEq D]

theorem expanded_adjust (h : r.Corrects w z) :
    r.expanded (r.adjust w z) =
      kron (fun i => powerAt (r.density_pos w i) (-(1/4))) *ᵥ r.expanded w := by
  rw [expanded,expanded,r.output_adjust,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    kron_mul,kron_mul]
  congr 2
  exact funext fun i => (r.density_power w z h _ i).symm

end Sites.Toral

end Holant.Pauli

