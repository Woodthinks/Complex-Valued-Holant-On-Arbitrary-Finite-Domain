import Holant.ClassicalFlowRecurrent
import Holant.ClassicalTurnAt

/-!
# Recurrence survives all toral changes

The strict support and rank witnesses in these statements are taken
from the stationary scan. The balance equations always concern the
original tuple.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Pauli
namespace Sites.Selection

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly Replay
open Slot.Toral Channel.Saturation Channel.Filtration.Local Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {W : N.Selection} (A : W.Diagonal r) {v : V} (a : W.LabelsAt v)

  (w z t : ∀ v, Directions (r.localDirections v)) (H : Physical S)

include H A in
theorem branches_on : W.SameBranches (r.updated z t) := by
  intro v a
  have he := shifted_change A a (z v) (t v) H
  exact ⟨fun h => mt he.symmetric.zero h,fun h => mt he.zero h⟩

include H A in
theorem branches_positive : W.SameBranches (filteredAt r w) := by
  intro v a
  have he := filter_change A a (w v) H
  exact ⟨fun h => mt he.symmetric.zero h,fun h => mt he.zero h⟩

include H A in
theorem CompleteAt.on_tori (h : W.CompleteAt (filteredAt r w)) :
    W.CompleteAt (r.updated z t) := by
  apply h.lift_physical H (fun v => (r.phased_available (z v) (t v) H).source)
  intro v a
  exact (filter_change A a (w v) H).symmetric.trans (shifted_change A a (z v) (t v) H)

include H A in
theorem recurrent_on (h : W.CompleteAt (filteredAt r w)) : W.Recurrent (r.updated z t) :=
  recurrent (branches_on A z t H) (h.on_tori A w z t H)

include H A in
theorem CompleteAt.on_positive (h : W.CompleteAt (filteredAt r w)) :
    W.CompleteAt (filteredAt r z) := by
  apply h.lift_physical H (fun v => (r.output_available H (z v)).source)
  intro v a
  exact (filter_change A a (w v) H).symmetric.trans (filter_change A a (z v) H)

include H A in
theorem recurrent_positive (h : W.CompleteAt (filteredAt r w)) : W.Recurrent (filteredAt r z) :=
  recurrent (branches_positive A z H) (h.on_positive A w z H)

end Sites.Selection

end Holant.Pauli

