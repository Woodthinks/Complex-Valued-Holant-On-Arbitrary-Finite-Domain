import Holant.ChannelFlagSurveySpots
import Holant.ClassicalFiniteRetained

/-! A local frame is fixed on registered positions and carries every
unregistered passage into the prescribed finite projective list. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}


open Channel.Filtration.Physical (Input)
open Ready.Retained Slot.Array
variable {M J : FiniteForm.Menu} {K : W.Charts M} {f : Input ℂ D I}


def Selected (K : W.Charts M) (F : W.Slots) (f : Input ℂ D I)
    (J : FiniteForm.Menu) : Prop :=
  (∀ x : W.Point, W.hit f x → ∀ h : W.witnessed x, chosen F x = (K x.1).U x.2.1 x.2.2 h) ∧
  (∀ (x y : W.Point) (Q : Matrix (SpaceAt x) (SpaceAt y) ℂ),
    W.Passage f x y Q → ¬ W.hit f x →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i j,c * ((chosen F x).val * Q * (chosen F y).valᵀ) i j ∈ J.values)

end Holant.Pauli.Sites.Selection
