import Holant.UniformBlocks
import Holant.ChannelFlagExtendBasis

/-! A simultaneous unitary completion for the padded coordinates.
The same frame works at every vertex and for every local input. -/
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
variable {N} (r : N.Toral) [DecidableEq D] (pin : (Σ v,I v) ≃ C × Bool)

open Change.Torus Holant.Cartan Finset


open Channel.Filtration.Local

variable {v : V}


theorem coordinate_iso (hσ : N.σ = Many.Local.other pin) (he : ∀ p,N.e p = Equiv.refl D) :
    ∃ U : (Σ v,I v) → Op D, (∀ p, (U p)ᴴ * U p = 1) ∧
      (∀ a b, pin b = ((pin a).1,!(pin a).2) → U b = (U a)ᴴᵀ) ∧
      ∀ p, U p * N.rotated r.Q p = N.codeMatrix p := by
  have hi (t : N.Sources) : ∃ g : (Op D)ˣ,
      (g.valᴴ * g.val = 1 ∧ g.val * N.rotated r.Q t.val = N.codeMatrix t.val) ∧
      ((g.invᵀ)ᴴ * g.invᵀ = 1 ∧ g.invᵀ * N.rotated r.Q (N.σ t.val) = N.codeMatrix (N.σ t.val)) := by
    obtain ⟨U,hu,hv⟩ := N.paired_iso r.Q he r.frames.2 t
    refine ⟨⟨U.val,U.valᴴ,rot_right U,rot_left U⟩,⟨rot_left U,hu⟩,?_,hv⟩
    change (U.valᴴᵀ)ᴴ * U.valᴴᵀ = 1
    rw [show (U.valᴴᵀ)ᴴ = U.valᵀ by ext; simp,
      ← Matrix.transpose_mul,rot_left,Matrix.transpose_one]
  obtain ⟨g,hg⟩ := N.lift_group pin hσ
    (fun p M => Mᴴ * M = 1 ∧ M * N.rotated r.Q p = N.codeMatrix p) hi
  refine ⟨fun p => primal (g (pin p).1) (pin p).2,fun p => (hg p).1,?_,fun p => (hg p).2⟩
  intro a b hab
  have hd (c : C) : (g c).inv = (g c).valᴴ := by
    have hh := (hg (pin.symm (c,false))).1
    rw [pin.apply_symm_apply] at hh
    change (g c).valᴴ * (g c).val = 1 at hh
    exact (left_inv_eq_right_inv hh (g c).val_inv).symm
  dsimp only
  rw [hab]
  simp only [primal,hd]
  cases (pin a).2 <;> ext <;> simp

end Toral
end Holant.Pauli.Sites
