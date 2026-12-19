import Holant.EmpiricalBridge
import Holant.EmpiricalReplay
import Holant.ChannelFlagSpinReadout

/-! Transport to the active coordinates before and after a paired
unitary refinement of the weight spaces. -/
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


open Channel.Filtration.ReplayOp.Spin
variable (w t : ∀ v, Directions (r.localDirections v))

def coordinatesAt (v : V) :=
  turn (System.localQ r.Q v) (r.phased (w v) (t v))

theorem rotate_prepared (hσ : N.σ = Many.Local.other pin) (he : ∀ p,N.e p = Equiv.refl D) :
    ∃ U : (Σ v,I v) → Op D, (∀ p, (U p)ᴴ * U p = 1) ∧
      (∀ a b, pin b = ((pin a).1,!(pin a).2) → U b = (U a)ᴴᵀ) ∧
      (∀ p, U p * N.rotated r.Q p = N.codeMatrix p) ∧
      ∀ v, Channel.Filtration.ReplayOp.Spin.M U v *ᵥ r.updated w t v =
        N.pad (r.coordinatesAt w t) v := by
  obtain ⟨U,hu,hd,hU⟩ := r.coordinate_iso pin hσ he
  refine ⟨U,hu,hd,hU,fun v => ?_⟩
  have hx : kron (fun i => N.rotated r.Q ⟨v,i⟩) *ᵥ r.coordinatesAt w t v = r.updated w t v := by
    unfold rotated coordinatesAt updated rotatedInput
    rw [← kron_mul,← Matrix.mulVec_mulVec]
    change _ *ᵥ (kron (fun i => (System.localQ r.Q v i).val) *ᵥ _) = _
    rw [back]
    rfl
  rw [← hx,Channel.Filtration.ReplayOp.Spin.M,Matrix.mulVec_mulVec,kron_mul,← N.code_pad]
  simp only [hU]

end Toral
end Holant.Pauli.Sites
