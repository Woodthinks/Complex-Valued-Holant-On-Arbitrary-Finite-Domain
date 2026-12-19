import Holant.ClassicalLiftSample
import Holant.ClassicalRouteVisits

/-!
# The displayed visit table on all label tuples

At each visit a single circuit realizes the normalized transfer on
every nonzero component and zero on all remaining tuples.
-/

set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped Kronecker Classical MatrixOrder ComplexOrder

namespace Route

variable {X : Type} [Fintype X] [DecidableEq X]

def canonical (T : Op (X × X)) : Map X X :=
  if h : ∃ A, Represents T A then h.choose else 0

theorem Represents.canonical_eq {T : Op (X × X)} {A : Map X X} (h : Represents T A) :
    canonical T = A := by
  have he : ∃ B, Represents T B := ⟨_,h⟩
  rw [canonical,dite_eq_left he]
  exact he.choose_spec.unique h

end Route

namespace Sites.Selection

open Conditional Slot Change Assembly Route Transition Slot.Hilbert

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection)
  (f : ∀ v, Config (Local I (fun _ => D) v) → ℂ)
  (v : V) (i j : W.Positions v) (a : W.LabelsAt v)

abbrev sampleGate := Slot.Array.sample (W.grids v) (f v) i j a
abbrev transition := canonical (W.sampleGate f v i j a)
abbrev firstSpace := Slot.Array.source (W.grids v) i a
abbrev connector (M : Matrix (W.Row v a i) (W.Row v a j) ℂ) :=
  Slot.Array.flow (W.grids v) i j a M

theorem display_code (H : Physical S) :
    Display.Code S (arena (N.P v)) (family (W.E v)) :=
  ⟨family_sectors (fun t => (W.item ⟨v,t⟩).panel.sectors),
    copied_family H (fun t => (W.item ⟨v,t⟩).panel.gate)⟩

variable {W f v}

theorem transition_inactive (ne : i ≠ j) (ha : W.ketAt f v a = 0) :
    W.transition f v i j a = 0 :=
  (Slot.Array.sample_zero (W.grids v) (f v) i j a
    (fun t => (W.item ⟨v,t⟩).panel.sectors) (by simpa using ne) ha).canonical_eq

variable (u : W.Flat f)

include u in
theorem transition_pure {c : ℂ} (hr : Change.Ready (c • W.ketAt f v a)) (b : hr.Bond i j)
    (Q : Change.Paired (c • W.ketAt f v a) i j) :
    W.transition f v i j a = Transition.C (W.connector v i j a Q.W) (W.connector v i j a Q.W)ᴴ :=
  (Slot.Array.sample_pure (W.grids v) (f v) i j a
    (fun t => (W.item ⟨v,t⟩).panel.sectors) (by simpa using b.2.1.symm)
    hr Q (u.proportional a hr b Q)).canonical_eq

include u in
theorem transition_mixed (ne : i ≠ j) {c : ℂ} (hr : Change.Ready (c • W.ketAt f v a))
    (b : ¬hr.Bond i j) :
    W.transition f v i j a = Z (W.firstSpace v i a) (W.firstSpace v j a)ᵀ :=
  (Slot.Array.sample_product (W.grids v) (f v) i j a
    (fun t => (W.item ⟨v,t⟩).panel.sectors) (by simpa using ne)
    hr (u.flat v a (fun he => ready_live hr (by rw [he,smul_zero]))) b).canonical_eq

include u in
theorem transition_step (ne : i ≠ j) {c : ℂ} (hr : Change.Ready (c • W.ketAt f v a)) :
    ∃ M, Step (W.firstSpace v i a) (W.firstSpace v j a)ᵀ M
      (W.transition f v i j a) (hr.Bond i j) := by
  have hs := (W.grids v i.1).position_iso i.2 (a i.1)
  have ht := (W.grids v j.1).position_iso j.2 (a j.1)
  by_cases e : hr.Bond i j
  · obtain ⟨Q⟩ := e.extract
    rw [transition_pure i j a u hr e Q,propext (iff_true_intro e)]
    exact ⟨_, bridge_step hs ht (u.proportional a hr e Q)⟩
  rw [transition_mixed i j a u ne hr e,propext (iff_false_intro e)]
  exact ⟨_,erase_step hs ht⟩

include u in
theorem transition_represents (ne : i ≠ j) :
    Represents (W.sampleGate f v i j a) (W.transition f v i j a) := by
  have hs (t : I v) := (W.item ⟨v,t⟩).panel.sectors
  by_cases ha : W.ketAt f v a = 0
  · rw [transition_inactive i j a ne ha]
    exact Slot.Array.sample_zero (W.grids v) (f v) i j a hs (by simpa using ne) ha
  obtain ⟨c,_,live⟩ := u.ready v
  have hr := live a ha
  by_cases e : hr.Bond i j
  · obtain ⟨Q⟩ := e.extract
    rw [transition_pure i j a u hr e Q]
    exact Slot.Array.sample_pure (W.grids v) (f v) i j a hs (by simpa using ne)
      hr Q (u.proportional a hr e Q)
  rw [transition_mixed i j a u ne hr e]
  exact Slot.Array.sample_product (W.grids v) (f v) i j a hs
    (by simpa using ne) hr (u.flat v a ha) e

include u in
theorem visit_gate (H : Physical S) (ne : i ≠ j) :
    Route.Available S (arena (N.P v)) (family (W.E v))
      (Physical.matrices (N.P v j.1)) (Physical.matrices (N.P v i.1))
      (W.transition f v i j) := by
  have hd := W.display_code v H
  have ht := Slot.Array.two_gate (W.grids v) (f v) i.1 i.2 j.1 j.2 H
    (fun t => (W.item ⟨v,t⟩).panel.sectors) (fun t => (W.item ⟨v,t⟩).panel.gate)
    (fun t => (W.item ⟨v,t⟩).gates) (u.available v)
  have hgate := Hilbert.test_gate H hd ht
    ((W.item ⟨v,i.1⟩).gates {i.2}) ((W.item ⟨v,j.1⟩).gates {j.2})
  exact display_map H hd hgate (fun a => (transition_represents i j a u ne).valid)
    (fun a => (transition_represents i j a u ne).positive)

end Sites.Selection

end Holant.Pauli

