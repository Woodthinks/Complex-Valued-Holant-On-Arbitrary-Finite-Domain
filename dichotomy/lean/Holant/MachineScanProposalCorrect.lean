import Holant.MachineScanProposals
import Holant.MachineScanPageReplay

/-! The numerical page prepared by a strict probe realizes the exact
replacement numbered profile chosen by the geometric scan. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart Oracle.Chart.Transfer
open scoped Classical
open Conditional Replay Slot Change Assembly Filtration.Spectra
open Slot.Array MatchedSpace Descent

variable {α C D V Y K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V] {I : V → Type}
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  [∀ p, DecidableEq (B p)]{N : Sites S I B} {f : ∀ v, Config (Local I B v) → ℂ}
  {A : Audience α D} {R : ∀ p, Placement α D (B p)} {n : ℕ} {Z : Set ℂ}
  [DecidableEq D] [Nonempty D] [Fintype Y] [DecidableEq Y] [Field K] [Field Ω]
  {π : Place Ω} {ρ : K →+* Ω} {W : N.Scan} {d : ℕ}

variable (H : Physical S) (ha : N.Observes f n Z A R) (checked : W.selection.Scanned A R)
  {v : V} {t : I v} {i : (W.slot ⟨v,t⟩).U.L.I}
  {s : Finset (W.selection.Positions v)} {ht : (⟨t,i⟩ : W.selection.Positions v) ∉ s}
  {a : BasisMap (B ⟨v,t⟩) Y Ω} {q : Page d Y K}

/-- The arithmetic cut probe resets the page when it grew the register.
Otherwise it records the two children of exactly the requested slot. -/
theorem Entry.cut_page (E : W.Entry A R f v t i s ht) (depict : Depicts π ρ a (W.slot ⟨v,t⟩) q)
    {k : Fin d} (address : k.val = (W.slot ⟨v,t⟩).tag i)
    {U : N.Numbered ⟨v,t⟩} (next : E.NewSlot H ha checked U)
    {M : Page.Copy Y K}
    (w : (a.pair a).Holds π ρ (Center.exchangeGate E.M) M)
    (square : (a.pair a).Holds π ρ (Register.control (block E.M) (block E.M)) (M * M))
    (grow : Fintype.card (W.slot ⟨v,t⟩).U.J < E.M.n ↔ q.copy ≠ M * M) :
    Depicts π ρ a U (if q.copy ≠ M * M then Page.whole (M * M) else q.split k M) := by
  rcases next with ⟨hn,rfl⟩ | ⟨e,he,q',ready,drop,rfl⟩
  · rw [ite_eq_left (grow.mp hn)]
    exact Depicts.reset H E.labeled (ha.full ⟨v,t⟩) square
  · have hc : E.M.n = Fintype.card (W.slot ⟨v,t⟩).U.J := by simpa using Fintype.card_congr e
    have hn : ¬ q.copy ≠ M * M := fun h => (grow.mpr h).ne hc.symm
    rw [ite_eq_right hn]
    have step : (a.pair a).Holds π ρ ((Grid.splitter i E.M e q').nextGrid.gate {none}) M := by
      rw [← Grid.split_gate i E.M e q'] at w
      exact w
    exact depict.split address (checked ⟨v,t⟩) (Grid.splitter i E.M e q') ready drop step

end Holant.Pauli.Sites.Scan
