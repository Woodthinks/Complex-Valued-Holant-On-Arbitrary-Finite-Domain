import Holant.ClassicalScanDone
import Holant.ClassicalScanInitial
import Holant.ClassicalScanAssign

/-!
# A single certificate for every controlled cut in one scan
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


omit [∀ p, DecidableEq (B p)] [DecidableEq D] [Nonempty D] in
theorem normalization (W : N.Scan) (f : ∀ v, Config (Local I B v) → ℂ) (v : V) :
    ∃ c : W.selection.LabelsAt v → ℂ, (∀ a, c a ≠ 0) ∧
      ∀ a, W.selection.ketAt f v a ≠ 0 → NormOne (c a • W.selection.ketAt f v a) := by
  have ex (a : W.selection.LabelsAt v) :
      ∃ c : ℂ, c ≠ 0 ∧
      (W.selection.ketAt f v a ≠ 0 → NormOne (c • W.selection.ketAt f v a)) := by
    by_cases ht : W.selection.ketAt f v a = 0
    · exact ⟨1,one_ne_zero,fun g => (g ht).elim⟩
    obtain ⟨c,hc,hu⟩ := normalize ht
    exact ⟨c,hc,fun _ => hu⟩
  choose c hc hu using ex
  exact ⟨c,hc,hu⟩

def EntryGoal (W : N.Scan) (f : ∀ v, Config (Local I B v) → ℂ)
    (v : V) (t : I v) (i : (W.slot ⟨v,t⟩).U.L.I)
    (s : Finset (W.selection.Positions v)) (ht : (⟨t,i⟩ : W.selection.Positions v) ∉ s) : Prop :=
  ∀ a, Slot.Array.table (W.selection.grids v) (f v) t i s a ≠ 0 →
    Terminal (cutState (W.selection.grids v) t i s ht (f v) (W.normalization f v).choose a)

structure Entry (W : N.Scan) (A : Audience α D) (R : ∀ p, Placement α D (B p))
    (f : ∀ v, Config (Local I B v) → ℂ)
    (v : V) (t : I v) (i : (W.slot ⟨v,t⟩).U.L.I)
    (s : Finset (W.selection.Positions v)) (ht : (⟨t,i⟩ : W.selection.Positions v) ∉ s) where
  M : Blocks (B ⟨v,t⟩) (Config (Local I B v) × Config (Local I B v))
  scalar : ℂ
  nonzero : scalar ≠ 0
  matrix : M.rho = scalar • Center.retain (family (W.selection.E v))
    (Slot.Array.table (W.selection.grids v) (f v) t i s)
  exchange : ((N.position ⟨v,t⟩).pair (N.position ⟨v,t⟩)).Allows S (Center.exchangeGate M)
  replay : A.double (R ⟨v,t⟩) (Center.exchangeGate M)
  labeled : RegisterAt A (R ⟨v,t⟩) S (N.position ⟨v,t⟩) (N.active ⟨v,t⟩) (block M)
  result : Fintype.card (W.slot ⟨v,t⟩).U.J < M.n ∨
    ∃ e : Fin M.n ≃ (W.slot ⟨v,t⟩).U.J, (∀ j, (W.slot ⟨v,t⟩).U.E (e j) = block M j) ∧
      ∃ U : ∀ j, Split ((W.slot ⟨v,t⟩).U.L.position i j) M (e.symm j),
        (Grid.splitter i M e U).nextGrid.Ready (Grid.allowed (N.position ⟨v,t⟩) S A (R ⟨v,t⟩)) ∧
        ((Grid.splitter i M e U).nextGrid.cost < (W.slot ⟨v,t⟩).U.L.cost ∨ W.EntryGoal f v t i s ht)

abbrev Ledger (W : N.Scan) (A : Audience α D) (R : ∀ p, Placement α D (B p))
    (f : ∀ v, Config (Local I B v) → ℂ) :=
  ∀ v t i s ht, W.Entry A R f v t i s ht

include H hf ha h in
theorem ledger (hs : W.selection.FullAt f) : Nonempty (W.Ledger A R f) := by
  have ex (v t i s ht) : Nonempty (W.Entry A R f v t i s ht) := by
    obtain ⟨hc,hu⟩ := (W.normalization f v).choose_spec
    obtain ⟨M,b,hb,hm,hx,hr,hr',hg⟩ := h.cut H hf ha v (hs v) t i s ht hc hu
    exact ⟨⟨M,b,hb,hm,hx,hr,hr',hg⟩⟩
  exact ⟨fun v t i s ht => Classical.choice (ex v t i s ht)⟩

def Entry.Strict {v t i s ht} (E : W.Entry A R f v t i s ht) : Prop :=
  Fintype.card (W.slot ⟨v,t⟩).U.J < E.M.n ∨ ∃ j k,
    (W.slot ⟨v,t⟩).U.E k = block E.M j ∧ 1 < E.M.a j ∧
      E.M.a j < Fintype.card ((W.slot ⟨v,t⟩).U.L.T k i)

omit [DecidableEq D] [Nonempty D] in
theorem Entry.goal {v t i s ht} (E : W.Entry A R f v t i s ht) (hn : ¬ E.Strict) :
    W.EntryGoal f v t i s ht := by
  obtain ⟨e,he,U,_,hU⟩ := E.result.resolve_left (fun h => hn (.inl h))
  refine hU.resolve_left fun hb => ?_
  obtain ⟨j,hj,hk⟩ := (Grid.split_drop _ _ _ _).mp hb
  exact hn (.inr ⟨j,e j,he j,hj,hk⟩)

omit [DecidableEq D] [Nonempty D] in
theorem complete (hs : W.selection.FullAt f) (L : W.Ledger A R f)
    (hl : ∀ v t i s ht, ¬ (L v t i s ht).Strict) : W.selection.CompleteAt f := by
  intro v
  obtain ⟨hc,hu⟩ := (W.normalization f v).choose_spec
  refine ⟨_,hc,fun a ha => ⟨hu a ha,?_,?_⟩⟩
  · rintro ⟨t,i⟩
    have hp := Filtration.Positive.full_slot (W.selection.grids v) (f v) a t i
      ((hs v t).full (W.selection.grids v) t a ha)
    rw [reduced_scale]
    exact hp.smul (Slot.Array.scaled (hc a))
  rintro ⟨t,i⟩ s ht Y hY U
  have hp (b : W.selection.LabelsAt v) (hb : W.selection.ketAt f v b ≠ 0) :=
    Filtration.Positive.full_slot (W.selection.grids v) (f v) b t i
      ((hs v t).full (W.selection.grids v) t b hb)
  have he' (t : I v) := (W.slot ⟨v,t⟩).U.panel.sectors
  have hx := (L v t i s ht).goal (hl v t i s ht)
  exact (hx a ((table_live (W.selection.grids v) (f v) t i s he' ht a (hp a)).mpr ha)).bundle U

end Scan
end Sites

end Holant.Pauli

