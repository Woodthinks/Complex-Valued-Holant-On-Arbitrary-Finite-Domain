import Holant.MachineScanCopies
import Holant.MachineScanSignal
import Holant.ClassicalScanOrder

/-! Arithmetic tests for the two stopping rules in the scan. -/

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

variable {v : V} {t : I v} {i : (W.slot ⟨v,t⟩).U.L.I}
    {s : Finset (W.selection.Positions v)} {ht : (⟨t,i⟩ : W.selection.Positions v) ∉ s}
    {K : Type} [Field K] {π : Place K} {p : ℕ} [CharP K p]
    {Q T U : Matrix (B ⟨v,t⟩ × B ⟨v,t⟩) (B ⟨v,t⟩ × B ⟨v,t⟩) K}

omit [Nonempty D] [DecidableEq D] in
theorem Entry.increases (E : W.Entry A R f v t i s ht) (hp : Fintype.card (B ⟨v,t⟩) < p)
    (hq : Along π ((W.slot ⟨v,t⟩).U.L.gate ∅) Q)
    (hu : Along π (Register.control (block E.M) (block E.M)) U) :
    Fintype.card (W.slot ⟨v,t⟩).U.J < E.M.n ↔ Q ≠ U := by
  rw [Grid.empty] at hq
  constructor
  · intro l
    exact number_changed hp (W.slot ⟨v,t⟩).U.panel.sectors hq E.labeled.sectors hu
      (by simpa using l.ne)
  intro z
  refine E.result.elim id ?_
  rintro ⟨e,he,_⟩
  exact (z (same_copy hu hq e (fun j => (he j).symm)).symm).elim

omit [Nonempty D] [DecidableEq D] in
theorem Entry.proper (E : W.Entry A R f v t i s ht)
    (e : Fin E.M.n ≃ (W.slot ⟨v,t⟩).U.J) (he : ∀ j, (W.slot ⟨v,t⟩).U.E (e j) = block E.M j)
    (u : ∀ k, Split ((W.slot ⟨v,t⟩).U.L.position i k) E.M (e.symm k)) :
    E.Strict ↔ (Grid.splitter i E.M e u).nextGrid.cost < (W.slot ⟨v,t⟩).U.L.cost := by
  rw [Grid.split_drop]
  constructor
  · rintro (grow|⟨j,k,z,h₁,h₂⟩)
    · have q := Fintype.card_congr e
      rw [Fintype.card_fin] at q
      omega
    have l := (W.slot ⟨v,t⟩).U.panel.sectors
    have a : Oracle.Chart.Cut (W.slot ⟨v,t⟩).U.E := ⟨l.idem,l.orth,l.live⟩
    have ek := a.injective (z.trans (he j).symm)
    subst k
    exact ⟨j,h₁,h₂⟩
  rintro ⟨j,g,l⟩
  exact .inr ⟨j,e j,he j,g,l⟩

omit [Nonempty D] [DecidableEq D] in
theorem Entry.strict_iff (E : W.Entry A R f v t i s ht)
    (hp : Fintype.card (B ⟨v,t⟩) < p) (hr : Fintype.card (B ⟨v,t⟩)^2 < p)
    (hq : Along π ((W.slot ⟨v,t⟩).U.L.gate ∅) Q)
    (ht' : Along π ((W.slot ⟨v,t⟩).U.L.gate {i}) T)
    (hu : Along π (Center.exchangeGate E.M) U)
    (hw : Along π (Register.control (block E.M) (block E.M)) (U * U)) :
    E.Strict ↔ Q ≠ U * U ∨ signal Q T U ≠ 0 := by
  rw [← E.increases hp hq hw]
  rcases E.result with h|⟨e,he,u,_⟩
  · exact iff_of_true (.inl h) (.inl h)
  have q := Fintype.card_congr e
  rw [Fintype.card_fin] at q
  rw [or_iff_right (not_lt_of_ge q.le),E.proper e he u]
  rw [← Grid.split_gate i E.M e u] at hu
  exact lower hr (W.slot ⟨v,t⟩).U.panel.sectors (Grid.splitter i E.M e u) hq ht' hu

end Holant.Pauli.Sites.Scan
