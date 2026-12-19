import Holant.EmpiricalFrames
import Holant.EmpiricalGauge

/-! Simultaneous translation into the final chart axes. -/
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


variable (w t : ∀ v, Directions (r.localDirections v))

theorem spin_chart (hσ : N.σ = Many.Local.other pin) (he : ∀ p,N.e p = Equiv.refl D)
    (u : Many.Group C D) (hu : ∀ c, Channel.Filtration.Triangular.dot (u c) = 1) :
    ∃ U : (Σ v,I v) → Op D, (∀ p, (U p)ᴴ * U p = 1) ∧
      (∀ a b, pin b = ((pin a).1,!(pin a).2) → U b = (U a)ᴴᵀ) ∧
      (∀ p, U p * N.rotated r.Q p = matrixAtPort pin u p * N.codeMatrix p) ∧
      ∀ v, Channel.Filtration.ReplayOp.Spin.M U v *ᵥ r.updated w t v =
        Many.Local.act pin u (N.pad (r.coordinatesAt w t)) v := by
  obtain ⟨U,hi,hd,hc,hx⟩ := r.rotate_prepared pin w t hσ he
  refine ⟨fun p => matrixAtPort pin u p * U p,fun p => ?_,fun a b hab => ?_,fun p => ?_,fun v => ?_⟩
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ (matrixAtPort _ _ _),
      iso_at pin u hu,Matrix.one_mul,hi]
  · dsimp only
    rw [dual_at pin u hu a b hab,hd a b hab,Matrix.conjTranspose_mul,Matrix.transpose_mul]
  · dsimp only
    rw [Matrix.mul_assoc,hc]
  rw [local_kron,← hx,Matrix.mulVec_mulVec,Channel.Filtration.ReplayOp.Spin.M,
    Channel.Filtration.ReplayOp.Spin.M,kron_mul]
  rfl

end Toral
end Holant.Pauli.Sites
