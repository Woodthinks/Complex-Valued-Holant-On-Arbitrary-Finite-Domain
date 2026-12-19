import Holant.EmpiricalPhase
import Holant.EmpiricalNorm

/-! Independent phase filtering commutes with every fitted density.
The phase itself can have nonzero finite-place valuation. -/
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

variable {v : V}

open Channel.Filtration.Spectra
variable (w t : Directions (r.localDirections v))

def spins (i : I v) := angleGate (r.Q ⟨v,i⟩) (r.angles t i)
def phased := kron (r.spins t) *ᵥ r.output w
def rotatedInput : (I v → D) → ℂ := kron (N.maps v) *ᵥ r.phased w t

theorem spin_iso (i : I v) : (r.spins t i)ᴴ * r.spins t i = 1 :=
  angleGate_left _ _

theorem phased_norm (hw : r.fitted w) : NormOne (r.phased w t) := by
  have he := r.output_norm hw
  change r.output w ⬝ᵥ star (r.output w) = 1 at he
  change r.phased w t ⬝ᵥ star (r.phased w t) = 1
  rw [dotProduct_comm] at he ⊢
  rw [phased,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    kron_star,kron_mul]
  simp only [r.spin_iso,kron_one,Matrix.one_mulVec,he]

variable [DecidableEq D] (H : Physical S)
include H

theorem phased_available : Included (N.P v) S (N.maps v) (r.phased w t) := by
  apply (r.output_available H w).filtered H
  intro i
  exact returns.closed (angleGate_allowed ((r.L.spot v).one_mem i) ((r.L.spot v).mul i)
    (show r.angles t i ∈ toral (N.returnSet ⟨v,i⟩) (r.Q ⟨v,i⟩) from (t i).property))

theorem phased_rho (i : I v) :
    reduced (r.phased w t) (Change.Bundle.one _ i) =
      reduced (r.output w) (Change.Bundle.one _ i) := by
  obtain ⟨z,hz,he⟩ := r.output_log H w i
  rw [phased,Change.reduced_expand _ (r.spin_iso t),← he]
  exact angleGate_density _ _ _

theorem rotatedInput_rho (i : I v) :
    reduced (r.rotatedInput w t) (Change.Bundle.one (fun _ : I v => D) i) =
      reduced (r.expanded w) (Change.Bundle.one (fun _ : I v => D) i) := by
  rw [rotatedInput,expanded,Change.reduced_expand _ (N.included v).iso,
    Change.reduced_expand _ (N.included v).iso,r.phased_rho w t H]

end Toral
end Holant.Pauli.Sites
