import Holant.UniformBlocks
import Holant.ClassicalProbeBound
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! Isometric transfer of the occupied support and its nonzero spectrum. -/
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
variable [DecidableEq D]

def expanded (w : Directions (r.localDirections v)) : (I v → D) → ℂ :=
  kron (N.maps v) *ᵥ r.output w

theorem expanded_support (w : Directions (r.localDirections v)) (i : I v) :
    SupportOf (reduced (r.expanded w) (Change.Bundle.one (fun _ : I v => D) i))
      (N.active ⟨v,i⟩) := by
  have hi := (N.included v).iso
  have he := Change.reduced_expand (N.maps v) hi (r.output w) i
  have hu := filtered_full (System.localQ r.Q v) (N.rescaled r.c v) (r.angles w) i
    ((r.L.spot v).full i)
  have hr := Change.reduced_psd (r.expanded w) (Change.Bundle.one (fun _ : I v => D) i)
  have h : powerAt hr 0 = N.active ⟨v,i⟩ := by
    refine (powerAt_expand hr hu.posSemidef (hi i) he.symm 0).trans ?_
    rw [powerAt_zero hu,Channel.expand,Matrix.mul_one]
    rfl
  rw [← h]
  exact powerAt_support hr

theorem expanded_list {Z : Set ℂ} (w : Directions (r.localDirections v)) (i : I v)
    (z : N.Kept ⟨v,i⟩ → ℝ)
    (he : Mixing.realRotate (r.Q ⟨v,i⟩) z = reduced (r.output w) (Change.Bundle.one _ i))
    (h : ∀ x, (z x : ℂ) ∈ Z) :
    In Z (reduced (r.expanded w) (Change.Bundle.one (fun _ : I v => D) i)) := by
  rw [expanded,Change.reduced_expand _ (N.included v).iso,Mass.embedding
    ((N.included v).iso i) (Change.reduced_psd _ _)]
  have hi : ((r.Q ⟨v,i⟩).valᴴ)ᴴ * (r.Q ⟨v,i⟩).valᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose,Mixing.unitary_right]
  rw [← Mass.embedding hi (Change.reduced_psd _ _),← he]
  have hg : Channel.expand (r.Q ⟨v,i⟩).valᴴ (Mixing.realRotate (r.Q ⟨v,i⟩) z) =
      Matrix.diagonal (fun x => (z x : ℂ)) := expand_pull (rot_left (r.Q ⟨v,i⟩)) _
  rw [hg]
  intro c hc _
  rw [spectrum_diagonal] at hc
  obtain ⟨x,rfl⟩ := hc
  exact h x

end Toral
end Holant.Pauli.Sites
