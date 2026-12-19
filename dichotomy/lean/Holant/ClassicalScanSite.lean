import Holant.ClassicalScanProbe

/-!
# Simultaneous probes after any number of local updates
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites

open Conditional Replay Slot Change Assembly Filtration.Spectra

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  [∀ p, DecidableEq (B p)]
  {N : Sites S I B} {f : ∀ v, Config (Local I B v) → ℂ}
  {A : Audience α D} {R : ∀ p, Placement α D (B p)}
  {n : ℕ} {Z : Set ℂ}

namespace Selection

open Slot.Array

variable [DecidableEq D] [Nonempty D] {W : N.Selection}
    (H : Physical S) (hf : N.Prepared f n Z) (ha : N.Observes f n Z A R)
    (h : W.Scanned A R)

include H hf ha h in
theorem Scanned.labels (v : V) (t : I v) :
    RegisterAt A (R ⟨v,t⟩) S (N.position ⟨v,t⟩) (N.active ⟨v,t⟩)
      (named (branchSupport (W.E v) (f v) t)) ∧
    (Fintype.card (W.item ⟨v,t⟩).J < Fintype.card (Name (branchSupport (W.E v) (f v) t)) ∨
      Saturated (W.E v) (f v) t) := by
  have hs : Supports A (fun i => R ⟨v,i⟩) (W.E v) (f v) :=
    Mass.Scan.available_branches (P := N.P v) (K := fun i => N.active ⟨v,i⟩)
      H (hf.available v) (fun i => (h ⟨v,i⟩).1) (hf.supports v) (hf.spectra v)
      (fun i => hf.width ⟨v,i⟩) (hf.arity v) (hf.volume v) (ha.read v)
  exact label_probe t (P := N.P v) (K := fun i => N.active ⟨v,i⟩)
    (R := fun i => R ⟨v,i⟩) (E := W.E v)
    H (hf.available v) (fun i => (h ⟨v,i⟩).1) (hf.supports v) (hs t)

include H hf ha h in
theorem Scanned.cuts (v : V) (hs : ∀ t, Saturated (W.E v) (f v) t) :
    Cuts (W.grids v) A (fun i => R ⟨v,i⟩) (f v) := by
  have hi : Fintype.card (W.Positions v) ≤ n := by
    rw [Fintype.card_sigma]
    exact (Finset.sum_le_sum (fun i _ => (W.item ⟨v,i⟩).capacity)).trans (hf.slots v)
  exact Mass.Scan.available_cuts (W.grids v) (P := N.P v) (K := fun i => N.active ⟨v,i⟩)
    H (hf.available v) (fun i => (h ⟨v,i⟩).1) (fun i => (W.item ⟨v,i⟩).gates)
    (hf.supports v) hs (hf.spectra v) (fun i => hf.width ⟨v,i⟩)
    (hf.arity v) (hf.volume v) (hf.square v) hi (ha.read v)
    (fun i s => ((h ⟨v,i⟩).2.all (Grid.allowed_test (h ⟨v,i⟩).1) s).2)

include H hf ha h in
theorem Scanned.cut (v : V) (hs : ∀ t, Saturated (W.E v) (f v) t)
    (t : I v) (i : (W.item ⟨v,t⟩).L.I) (s : Finset (W.Positions v))
    (ht : (⟨t,i⟩ : W.Positions v) ∉ s)
    {c : W.LabelsAt v → ℂ} (hc : ∀ a, c a ≠ 0)
    (hu : ∀ a, W.ketAt f v a ≠ 0 → NormOne (c a • W.ketAt f v a)) :
    Grid.Outcome A (R ⟨v,t⟩) S (N.position ⟨v,t⟩) (N.active ⟨v,t⟩)
      (W.item ⟨v,t⟩).L i (family (W.E v)) (Slot.Array.table (W.grids v) (f v) t i s)
      (∀ a, Slot.Array.table (W.grids v) (f v) t i s a ≠ 0 →
        Terminal (cutState (W.grids v) t i s ht (f v) c a)) :=
  cut_probe (W.grids v) t i s H (hf.available v)
    (K := fun i => N.active ⟨v,i⟩) (R := fun i => R ⟨v,i⟩) (A := A)
    (fun i => (h ⟨v,i⟩).1) (hf.supports v) (fun i => N.active_ne ⟨v,i⟩)
    (fun i => (h ⟨v,i⟩).2) (h.cuts H hf ha v hs t i s ht) ht hc hu (hs t)

end Selection
end Sites

end Holant.Pauli

