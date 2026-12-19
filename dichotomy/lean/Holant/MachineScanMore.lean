import Holant.MachineScanCopies
import Holant.ClassicalScanOrder

/-! The label test compares copy tensors over the base field.
Saturation forces the two registers to agree up to permutation. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Sites.Scan

open Matrix Channel Cook.Directed Oracle.Chart
open scoped MatrixOrder ComplexOrder Kronecker Classical

open Conditional Replay Slot Change Assembly Filtration.Spectra
open Slot.Array MatchedSpace Descent Oracle.Chart.Transfer

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  [∀ p, DecidableEq (B p)]
  {N : Sites S I B} {f : ∀ v, Config (Local I B v) → ℂ}
  {A : Audience α D} {R : ∀ p, Placement α D (B p)}
  {n : ℕ} {Z : Set ℂ}

variable [DecidableEq D] [Nonempty D] {W : N.Scan}
    (H : Physical S) (hf : N.Prepared f n Z)
    (h : W.selection.Scanned A R)

variable {v : V} {t : I v} {K : Type} [Field K] {π : Place K} {p : ℕ} [CharP K p]
    {Q T : Matrix (B ⟨v,t⟩ × B ⟨v,t⟩) (B ⟨v,t⟩ × B ⟨v,t⟩) K}

include H hf h in
theorem more_iff (ha : N.Observes f n Z A R) (hp : Fintype.card (B ⟨v,t⟩) < p)
    (hq : Along π ((W.slot ⟨v,t⟩).U.L.gate ∅) Q)
    (ht : Along π (Register.control (named (branchSupport (W.selection.E v) (f v) t))
      (named (branchSupport (W.selection.E v) (f v) t))) T) :
    W.More f ⟨v,t⟩ ↔ Q ≠ T := by
  rw [Grid.empty] at hq
  obtain ⟨g,z⟩ := h.labels H hf ha v t
  have k := (W.slot ⟨v,t⟩).U.panel
  constructor
  · exact fun u => number_changed hp k.sectors hq g.sectors ht (ne_of_lt u)
  intro a
  refine z.elim id ?_
  intro sat
  have r (i : Name (branchSupport (W.selection.E v) (f v) t)) :
      ∃ j, named (branchSupport (W.selection.E v) (f v) t) i = (W.slot ⟨v,t⟩).U.E j := by
    obtain ⟨b,e⟩ := named_exists i
    refine ⟨b t,e.symm.trans (sat b ?_)⟩
    intro m
    have s := powerAt_support (reduced_psd (project (W.selection.E v) (f v) b)
      (Change.Bundle.one (Local I B v) t))
    have u := s.kernel 1 (by
      rw [m,Matrix.mul_one]
      have u : unfoldAt (0 : Config (Local I B v) → ℂ) (Change.Bundle.one (Local I B v) t)
          (Change.Bundle.view (Local I B v) (Other t)) rfl = 0 := rfl
      rw [reduced,u,Matrix.zero_mul])
    rw [Matrix.mul_one] at u
    exact named_live i (e.symm.trans u)
  obtain ⟨σ,gσ⟩ := complete_register g.sectors k.sectors (g.total.trans k.total.symm) r
  exact (a (same_copy ht hq σ gσ).symm).elim

end Holant.Pauli.Sites.Scan
