import Holant.MachineScanTransport
import Holant.ClassicalScanLedger
import Holant.ChannelFlagSlots

/-! Applying the arithmetic test to the matched-cut witness supplied
by the geometric scan. -/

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
  {K : Type} [Field K] {π : Place K} {d : ℕ}
  {x y : Config (Local I B v) → π.A}
  {P : Matrix (B ⟨v,t⟩) (B ⟨v,t⟩) K}
  {Q T U : Matrix (Purify.Pair (Config (Local I B v))) (Purify.Pair (Config (Local I B v))) K}

include H hf h in
theorem Entry.observe (z : W.selection.FullAt f)
    (E : W.Entry A R f v t i s ht)
    (good : Filtration.Spectra.Good (Filtration.ReplayOp.Good π) (Mass.scan n Z))
    (hd : Fintype.card (B ⟨v,t⟩) ≤ d) (sep : Multiplicity.Distinct K d)
    (hx : π.A.subtype ∘ x = f v) (hy : π.A.subtype ∘ y = star (f v))
    (hp : Along π (N.active ⟨v,t⟩) P)
    (hq : Along π ((grid (W.selection.grids v)).gate ∅) Q)
    (ha : Along π ((grid (W.selection.grids v)).gate {⟨t,i⟩}) T)
    (hb : Along π ((grid (W.selection.grids v)).gate s) U) :
    ∃ D, Observed d (Purify.array (readOne (Local I B v) t) Q T U (π.reduce ∘ x)) P D ∧
      Along π (Center.exchangeGate E.M) D ∧ Along π (Register.control (block E.M) (block E.M))
        (D * D) := by
  have hi : Fintype.card (W.selection.Positions v) ≤ n := by
    rw [Fintype.card_sigma]
    exact (Finset.sum_le_sum (fun j _ => (W.selection.item ⟨v,j⟩).capacity)).trans (hf.slots v)
  have fam := Mass.Scan.family_in (W.selection.grids v)
    (P := N.P v) (K := fun j => N.active ⟨v,j⟩)
    H (hf.available v) (fun j => (h ⟨v,j⟩).1.toPanel)
    (fun j => (W.selection.item ⟨v,j⟩).gates)
    (hf.supports v) (z v) (hf.spectra v) (fun j => hf.width ⟨v,j⟩)
    (hf.arity v) (hf.volume v) (hf.square v) hi t i s ht
  rw [Grid.empty] at hq
  rw [← E.labeled.total] at hp
  exact Purify.retained (readOne (Local I B v) t) fam.live
    (Filtration.Positive.gate_star _ _) (Filtration.Positive.gate_star _ _)
    hq ha hb hx hy hp fam (fun a ha => good a (Or.inr ha))
    E.nonzero E.matrix hd sep

end Holant.Pauli.Sites.Scan
