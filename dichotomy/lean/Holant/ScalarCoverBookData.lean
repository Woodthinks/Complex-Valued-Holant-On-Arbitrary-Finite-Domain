import Holant.ClassicalRouteCycleTrace
import Holant.ScalarDeterminantPalette
import Holant.ScalarBookRetained
import Holant.ScalarCoverPairing

/-! The finite exclusions and the occupied physical blocks of a
phase-free cover. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Tour
open scoped Classical
def coverUnitExclusions (L : Set ℂ) (d : ℕ) {e : ℕ} (he : 0 < e) : Set ℂ :=
  (protect L ∪ protect (detNormalized L d)) ∪ (Pauli.FiniteForm.cycleTraceMenu d he).values

theorem finite_coverUnitExclusions {L : Set ℂ} (hL : L.Finite) (d : ℕ) {e : ℕ} (he : 0 < e) :
    (coverUnitExclusions L d he).Finite :=
  ((protect_finite hL).union (protect_finite (finite_detNormalized hL d))).union
    (Pauli.FiniteForm.cycleTraceMenu d he).finite

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots}
  {Ω : Type} {f : Input ℂ D I} (x : Ω → ∀ v, Occupied W f v)

theorem coverBlocks_exists {L : Set ℂ} (book : ∀ v, Book F f L v)
    (H : Holant.Pauli.Physical S) (avail : ∀ v, Assembly.Available (N.P v) S (f v))
    (complete : W.CompleteAt f) (normal : W.Normalized f A F) :
    Nonempty (∀ u, CoverBlock (A:=A) (F:=F) x u) := by
  refine ⟨fun u => Classical.choice ?_⟩
  obtain ⟨z,hz⟩ := (book u.2).nonzero_row (x u.1 u.2)
  exact block (A:=A) (F:=F) H avail complete normal u.2 (x u.1 u.2).val z
    (((book u.2).form (x u.1 u.2) z).trans_ne
      (mul_ne_zero ((book u.2).phase_ne_zero (x u.1 u.2)) hz))
end Holant.Pauli.Sites.Selection.Plan.Viewed
