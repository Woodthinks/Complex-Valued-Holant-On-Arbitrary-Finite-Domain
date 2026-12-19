import Holant.ClassicalScanOrder

/-!
# The next physical profile from a strict probe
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


variable {p : Σ v, I v}

structure Replaces (W W' : N.Scan) (p : Σ v, I v) (K : N.Numbered p) : Prop where
  here : W'.slot p = K
  rest : ∀ q, q ≠ p → q ≠ N.σ p → W'.slot q = W.slot q
  cheaper : W'.selection.cost < W.selection.cost

omit [DecidableEq D] [Nonempty D] in
include h ha in
theorem update (K : N.Numbered p) (hk : K.U.Screened A R)
    (hl : K.U.cost < (W.slot p).U.cost) :
    ∃ W' : N.Scan, W'.selection.Scanned A R ∧ W.Replaces W' p K := by
  obtain ⟨W',hw',he,hr⟩ := replace h ha p K hk
  refine ⟨W',hw',he,hr,Selection.cost_lt p ?_ ?_⟩
  · change (W'.slot p).U.cost < (W.slot p).U.cost
    rwa [he]
  exact fun q hq hq' => congrArg Numbered.U (hr q hq hq')

variable {v : V} {t : I v} {i : (W.slot ⟨v,t⟩).U.L.I}
    {s : Finset (W.selection.Positions v)} {ht : (⟨t,i⟩ : W.selection.Positions v) ∉ s}

def Entry.NewSlot (H : Physical S) (ha : N.Observes f n Z A R) (h : W.selection.Scanned A R)
    (E : W.Entry A R f v t i s ht) (K : N.Numbered ⟨v,t⟩) : Prop :=
  (Fintype.card (W.slot ⟨v,t⟩).U.J < E.M.n ∧
    K = Numbered.atomic H (R := R) E.labeled (ha.full ⟨v,t⟩)) ∨
  ∃ e : Fin E.M.n ≃ (W.slot ⟨v,t⟩).U.J,
    (∀ j, (W.slot ⟨v,t⟩).U.E (e j) = block E.M j) ∧
    ∃ (U : ∀ j, Split ((W.slot ⟨v,t⟩).U.L.position i j) E.M (e.symm j))
      (hu : (Grid.splitter i E.M e U).nextGrid.Ready
        (Grid.allowed (N.position ⟨v,t⟩) S A (R ⟨v,t⟩)))
      (hs : (Grid.splitter i E.M e U).nextGrid.cost < (W.slot ⟨v,t⟩).U.L.cost),
      K = (W.slot ⟨v,t⟩).factor (h ⟨v,t⟩) (Grid.splitter i E.M e U) hu hs

include H ha h in
theorem Entry.advance (E : W.Entry A R f v t i s ht) (hx : E.Strict) :
    ∃ (K : N.Numbered ⟨v,t⟩) (W' : N.Scan), W'.selection.Scanned A R ∧
      E.NewSlot H ha h K ∧ W.Replaces W' ⟨v,t⟩ K := by
  let p : Σ v, I v := ⟨v,t⟩
  by_cases hn : Fintype.card (W.slot p).U.J < E.M.n
  · let K := Numbered.atomic H (R := R) E.labeled (ha.full p)
    have hk : K.U.Screened A R := Profile.atomic_screened H (R := R) E.labeled (ha.full p)
    have hc : K.U.cost < (W.slot p).U.cost := by
      apply Profile.cost_lt
      left
      change Fintype.card (W.slot p).U.J < Fintype.card (Fin E.M.n)
      rwa [Fintype.card_fin]
    obtain ⟨W',hw',hg⟩ := update ha h K hk hc
    exact ⟨K,W',hw',.inl ⟨hn,rfl⟩,hg⟩
  obtain ⟨e,he,U,hu,_⟩ := E.result.resolve_left hn
  obtain ⟨j,k,hk,hj,ht'⟩ := hx.resolve_left hn
  have hs' := (W.slot p).U.panel.sectors
  have eq : k = e j := by
    apply hs'.under_unique (hs'.live k) (hs'.idem k)
    rw [he,← hk]
    exact hs'.idem k
  have hdrop : (Grid.splitter i E.M e U).nextGrid.cost < (W.slot p).U.L.cost :=
    (Grid.split_drop _ _ _ _).mpr ⟨j,hj,by rwa [← eq]⟩
  let K := (W.slot p).factor (h p) (Grid.splitter i E.M e U) hu hdrop
  have hs : K.U.Screened A R := ⟨(h p).1,hu⟩
  have hc : K.U.cost < (W.slot p).U.cost :=
    Profile.cost_lt (.inr ⟨rfl,hdrop⟩)
  obtain ⟨W',hw',hg⟩ := update ha h K hs hc
  exact ⟨K,W',hw',.inr ⟨e,he,U,hu,hdrop,rfl⟩,hg⟩

end Scan
end Sites

end Holant.Pauli

