import Holant.ScalarPhaseRetraction
import Holant.ScalarBookUnitPalette

/-! Compute the bounded phase palette before asking for any valuation
condition on the original book. The same palette works after any
correction by incidence phases and vertex constants. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Assembly Change Cook.Directed
open Channel.Filtration.Local (Directions)
open PhaseFlow
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} [DecidableEq D]
  {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
  {pin : (Σ v, I v) ≃ C × Bool} {P : Plan pin A F} (B : P.Viewed)

include B in
theorem raw_book_locally_listed (H : Physical S) (w z t : ∀ v, Directions (r.localDirections v))
    (hw : W.FullAt (filteredAt r w)) (hz : ∀ v, r.Corrects (w v) (z v))
    (hc : W.CompleteAt (filteredAt r w)) (v : V)
    {L : Set ℂ} (book : Book F (r.updated (fun v => r.adjust (w v) (z v)) t) L v)
    {r₀ u d : ℕ} (hr : Fintype.card (I v) ≤ r₀) (hd : Fintype.card D ≤ d)
    (hu : Fintype.card (Occupied W (r.updated (fun v => r.adjust (w v) (z v)) t) v) ≤ u) :
    PhaseFlow.Local.Listed (localBookPalette (D := D) L r₀ u d)
      (fun (i : I v) a => a.val i) (fun a => circlePhase (book.phase a)) :=
  B.corrected_book_locally_listed H w z t hw hz hc v book _ (fun _ => rfl) hr hd hu

include B in
theorem rephased_book_locally_listed (H : Physical S) (w z t : ∀ v, Directions (r.localDirections v))
    (hw : W.FullAt (filteredAt r w)) (hz : ∀ v, r.Corrects (w v) (z v))
    (hc : W.CompleteAt (filteredAt r w)) (v : V)
    {L : Set ℂ} (book : Book F (r.updated (fun v => r.adjust (w v) (z v)) t) L v)
    {r₀ u d : ℕ} (hr : Fintype.card (I v) ≤ r₀) (hd : Fintype.card D ≤ d)
    (hu : Fintype.card (Occupied W (r.updated (fun v => r.adjust (w v) (z v)) t) v) ≤ u)
    {k : Type} [Field k] (ν : Descent.Place k) (hν : ν.Avoids (localBookPalette (D := D) L r₀ u d))
    (g : Occupied W (r.updated (fun v => r.adjust (w v) (z v)) t) v → PhaseFlow.Unit ν)
    (c : PhaseFlow.Unit trivialPlace)
    (p : ∀ i : I v, W.J ⟨v,i⟩ → PhaseFlow.Unit trivialPlace)
    (hg : ∀ a, circleInclusion ν (g a) = c + (∑ i, p i (a.val i)) + circlePhase (book.phase a)) :
    PhaseFlow.Local.Listed (localBookPalette (D := D) L r₀ u d) (fun (i : I v) a => a.val i) g :=
  (B.raw_book_locally_listed H w z t hw hz hc v book hr hd hu).rephase ν hν g c p hg

end Holant.Pauli.Sites.Selection.Plan.Viewed
