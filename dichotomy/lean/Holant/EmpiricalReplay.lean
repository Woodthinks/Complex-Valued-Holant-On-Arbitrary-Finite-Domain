import Holant.EmpiricalTwist
import Holant.ClassicalProbeAll

/-! The same observer budget serves every phase in the local tori. -/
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

variable [DecidableEq D] (H : Physical S) {k : ℕ}
  {B : Set (Submodule ℝ (D → ℝ))} (hb : ∀ p, r.directions p ∈ B)
  (hk : ∀ v, Fintype.card (I v) ≤ k)
  (w t : ∀ v, Directions (r.localDirections v))
  (hw : ∀ v, r.fitted (w v))

def updated (v : V) := r.rotatedInput (w v) (t v)

include H hb hk hw
theorem prepared_phase :
    N.Prepared (r.updated w t) (budget (Fintype.card D) k)
        (Weight.Empirical.list B (Fintype.card D) (Fintype.card D ^ k)) := by
  apply prepare (N := N) (f := r.updated w t) (fun v => (r.phased_available (w v) (t v) H).source) _ _ hk
  · intro v i
    rw [updated,r.rotatedInput_rho _ _ H]
    exact r.expanded_support (w v) i
  intro v i
  rw [updated,r.rotatedInput_rho _ _ H]
  exact r.single_bound H hb (hw v) (hk v) i

theorem replay_phase {α : Type} (R : ∀ _ : Σ v,I v, Placement α D D) :
    ∃ W : N.Selection, W.CompleteAt (r.updated w t) ∧ W.ReplayedAt
      (N.observers (r.updated w t) (budget (Fintype.card D) k)
        (Weight.Empirical.list B (Fintype.card D) (Fintype.card D ^ k)) R)
      R (r.updated w t) :=
  Selection.universal H (r.prepared_phase H hb hk w t hw) R

end Toral
end Holant.Pauli.Sites
