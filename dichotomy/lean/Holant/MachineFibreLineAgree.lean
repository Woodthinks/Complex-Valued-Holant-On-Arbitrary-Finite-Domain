import Holant.ClassicalFiniteRetained
import Holant.MachineFibreLineWire
import Holant.MachineFibreLineList
import Holant.ChannelFlagWalkWire

/-! Coherence of chosen charts gives agreement of the individual
packet projectors transported across a physical wire. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli.Sites

open Matrix Holant.Channel Holant.Cook.Directed Conditional Slot Change
open Holant.ClassicalSum.Cycle.Transition
open scoped Classical MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}



variable {M : FiniteForm.Menu}

private theorem packet_agreement {t : N.Sources} {A : N.Profile t.val} {B : N.Profile (N.σ t.val)}
    (h : B = A.reverse (t:=t)) (X : A.Charts M) (Y : B.Charts M)
    (eq : HEq Y (X.reverse (t:=t))) :
    HEq Y.F (A.reflect (t:=t) X.F) := by
  subst B
  rw [eq_of_heq eq]
  exact HEq.rfl

theorem Selection.Coherent.packet {A : W.Charts M} (coh : W.Coherent A) :
    W.Agrees (Selection.packets A) := fun t =>
  packet_agreement (W.dual t) _ _ (coh t)

end Holant.Pauli.Sites
