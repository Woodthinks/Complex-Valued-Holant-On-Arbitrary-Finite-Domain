import Holant.ClassicalScanRound

/-!
# A terminating replayable scan from single labels and single slots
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

namespace Scan

open Slot.Array MatchedSpace

variable [DecidableEq D] [Nonempty D] {W : N.Scan}
    (H : Physical S) (hf : N.Prepared f n Z) (ha : N.Observes f n Z A R)
    (h : W.selection.Scanned A R)


variable {b d : ℕ} (T : Layout N b d)

def Idle (W : N.Scan) (A : Audience α D) (R : ∀ p, Placement α D (B p))
    (T : Layout N b d) (f : ∀ v, Config (Local I B v) → ℂ) :=
  (∀ p, ¬ W.More f p) ∧ W.selection.FullAt f ∧
    ∃ L : W.Ledger A R f, ∀ q, ¬ Active L T q

def Step (H : Physical S) (ha : N.Observes f n Z A R) (T : Layout N b d)
    (W W' : N.Scan) : Prop :=
  LabelStep H ha T W W' ∨ ((∀ p, ¬ W.More f p) ∧ W.selection.FullAt f ∧
    ∃ (h : W.selection.Scanned A R) (L : W.Ledger A R f), CutStep H ha h T L W')

theorem Step.decrease {H : Physical S} {ha : N.Observes f n Z A R} {T : Layout N b d}
    {W' : N.Scan} (g : Step H ha T W W') :
    W'.selection.cost < W.selection.cost := by
  rcases g with ⟨_,_,_,hm⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,hm⟩
  · exact hm.cheaper
  exact hm.cheaper

inductive Chain (H : Physical S) (ha : N.Observes f n Z A R) (T : Layout N b d) :
    N.Scan → N.Scan → ℕ → Prop where
  | start {U : N.Scan} (h : U.selection.Scanned A R) : Chain H ha T U U 0
  | next {U Y Z' : N.Scan} {k}
      (g : Chain H ha T U Y k) (hm : Step H ha T Y Z')
      (hz : Z'.selection.Scanned A R) : Chain H ha T U Z' (k+1)

theorem Chain.budget {H : Physical S} {ha : N.Observes f n Z A R} {T : Layout N b d}
    {W' : N.Scan} {k : ℕ} (g : Chain H ha T W W' k) :
    k + W'.selection.cost ≤ W.selection.cost := by
  induction g with
  | start => simp
  | next _ hm _ ih =>
    have he := hm.decrease
    omega

include H hf ha in
theorem run :
    ∃ (U Y : N.Scan) (k : ℕ), (∀ p, Fintype.card (U.slot p).U.J = 1 ∧
      Fintype.card (U.slot p).U.L.I = 1) ∧ Chain H ha T U Y k ∧
      k ≤ Fintype.card (Σ v, I v) * scanLimit d ∧
      Y.selection.Scanned A R ∧ Y.Idle A R T f ∧
      Y.selection.FullAt f ∧ Y.selection.CompleteAt f := by
  obtain ⟨U,hU,h0⟩ := initial H hf ha
  let valid := fun m : ℕ => ∃ (W : N.Scan) (k : ℕ), Chain H ha T U W k ∧
    W.selection.Scanned A R ∧ W.selection.cost = m
  have ex : ∃ m, valid m := ⟨_,U,0,.start hU,hU,rfl⟩
  obtain ⟨Y,k,g,hy,hk⟩ := Nat.find_spec ex
  have done (Z' : N.Scan) (hz : Z'.selection.Scanned A R) (hg : Step H ha T Y Z') : False := by
    have hend : valid Z'.selection.cost := ⟨Z',k+1,.next g hg hz,hz,rfl⟩
    exact (hg.decrease.trans_eq hk).not_ge (Nat.find_min' ex hend)
  rcases round H hf ha hy T with ⟨Z',hz,hg⟩ | ⟨hn,hs,L,hl⟩
  · exact (done Z' hz (.inl hg)).elim
  rcases hl with ⟨hi,hc⟩ | ⟨Z',hz,hg⟩
  · exact ⟨U,Y,k,h0,g,(Nat.le_add_right _ _).trans (g.budget.trans (U.selection.cost_le T.size)),
      hy,⟨hn,hs,L,hi⟩,hs,hc⟩
  exact (done Z' hz (.inr ⟨hn,hs,hy,L,hg⟩)).elim

end Scan
end Sites

end Holant.Pauli

