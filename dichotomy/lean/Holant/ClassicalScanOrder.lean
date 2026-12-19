import Holant.ClassicalScanLedger

/-!
# Ordered padded queries depending only on indices and bounds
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


variable {b d : ℕ}

abbrev Query {V : Type} (I : V → Type) (b d : ℕ) :=
  (Σ v, I v) × Option (Fin d × Finset (Fin b × Fin d))

structure Layout (N : Sites S I B) (b d : ℕ) where
  port : ∀ v, I v ↪ Fin b
  size : ∀ p, Fintype.card (B p) ≤ d
  priority : Query I b d → ℕ
  earlier : ∀ p q x, priority (p,none) < priority (q,some x)

def Layout.label (T : Layout N b d) (W : N.Scan) {p : Σ v, I v} (i : (W.slot p).U.L.I) :
    Fin d := ⟨(W.slot p).tag i, ((W.slot p).bounded i).trans_le (T.size p)⟩

def Layout.key (T : Layout N b d) (W : N.Scan) (v : V) :
    W.selection.Positions v ↪ Fin b × Fin d where
  toFun i := (T.port v i.1,T.label W (p := ⟨v,i.1⟩) i.snd)
  inj' := by
    rintro ⟨u,i⟩ ⟨t,j⟩ h
    have he : u = t := (T.port v).injective (congrArg Prod.fst h)
    subst t
    have hh : (W.slot ⟨v,u⟩).tag i = (W.slot ⟨v,u⟩).tag j :=
      congrArg (fun x => x.2.val) h
    exact congrArg (Sigma.mk u) ((W.slot ⟨v,u⟩).distinct hh)

def Layout.mask (T : Layout N b d) (W : N.Scan) (v : V)
    (s : Finset (Fin b × Fin d)) : Finset (W.selection.Positions v) :=
  Finset.univ.filter (fun u => T.key W v u ∈ s)

omit [∀ p, DecidableEq (B p)] [DecidableEq D] [Nonempty D] in
theorem Layout.mask_map (T : Layout N b d) (W : N.Scan) (v : V)
    (s : Finset (W.selection.Positions v)) : T.mask W v (s.map (T.key W v)) = s := by
  ext i
  simp [mask]

def More (W : N.Scan) (f : ∀ v, Config (Local I B v) → ℂ) (p : Σ v, I v) :=
  Fintype.card (W.slot p).U.J <
    Fintype.card (Name (branchSupport (W.selection.E p.1) (f p.1) p.2))

def Active (L : W.Ledger A R f) (T : Layout N b d) (q : Query I b d) : Prop :=
  ∃ (i : (W.slot q.1).U.L.I) (m : Finset (Fin b × Fin d)),
    q.2 = some (T.label W (p := q.1) i,m) ∧
    ∃ ht, (L q.1.1 q.1.2 i (T.mask W q.1.1 m) ht).Strict

omit [DecidableEq D] [Nonempty D] in
theorem complete_of_idle (hs : W.selection.FullAt f) (L : W.Ledger A R f)
    (T : Layout N b d) (hl : ∀ q, ¬ Active L T q) :
    W.selection.CompleteAt f := by
  apply complete hs L
  intro v t i s ht
  let m := s.map (T.key W v)
  have he : T.mask W v m = s := T.mask_map W v s
  intro hh
  apply hl (⟨v,t⟩,some (T.label W (p := ⟨v,t⟩) i,m))
  refine ⟨i,m,rfl,?_⟩
  change ∃ h, (L v t i (T.mask W v m) h).Strict
  rw [he]
  exact ⟨ht,hh⟩

end Scan
end Sites

end Holant.Pauli

