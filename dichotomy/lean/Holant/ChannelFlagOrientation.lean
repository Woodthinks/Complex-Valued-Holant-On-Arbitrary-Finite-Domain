import Holant.ChannelFlagBasisPlan

/-! Contravariant product frames on opposite physical incidences. -/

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
  {p : Σ v, I v}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

def Opposite (W : N.Selection) (F : W.Slots) : Prop :=
  ∀ t : N.Sources, HEq (F (N.σ t.val))
    (fun (j : (W.item t.val).J) (i : (W.item t.val).L.I) => FiniteForm.opposite (F t.val j i))

end Holant.Pauli.Sites.Selection
