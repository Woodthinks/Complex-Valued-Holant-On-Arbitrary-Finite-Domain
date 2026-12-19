import Holant.ClassicalScanSite
import Holant.ClassicalScanRanks

/-!
# Discharge of stationary scans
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

open Slot.Array MatchedSpace

variable [DecidableEq D] [Nonempty D] {W : N.Selection}
    (H : Physical S) (hf : N.Prepared f n Z) (ha : N.Observes f n Z A R)
    (h : W.Scanned A R)

def Settled (W : N.Selection) (f : ∀ v, Config (Local I B v) → ℂ) : Prop :=
  (∀ v t, Fintype.card (Name (branchSupport (W.E v) (f v) t)) ≤
    Fintype.card (W.item ⟨v,t⟩).J) ∧
  ∀ v t (i : (W.item ⟨v,t⟩).L.I) (s : Finset (W.Positions v)), (⟨t,i⟩ : W.Positions v) ∉ s →
    ∀ (M : Blocks (B ⟨v,t⟩) (Config (Local I B v) × Config (Local I B v))) (c : ℂ),
    c ≠ 0 → M.rho = c • Center.retain (family (W.E v))
      (Slot.Array.table (W.grids v) (f v) t i s) →
    M.n ≤ Fintype.card (W.item ⟨v,t⟩).J ∧
    ∀ e : Fin M.n ≃ (W.item ⟨v,t⟩).J, (∀ j, (W.item ⟨v,t⟩).E (e j) = block M j) →
      ¬ ∃ j, 1 < M.a j ∧ M.a j < Fintype.card ((W.item ⟨v,t⟩).L.T (e j) i)

include H hf ha h in
theorem Scanned.done (hd : W.Settled f) : W.FullAt f ∧ W.CompleteAt f := by
  have hs : W.FullAt f := fun v t =>
    (h.labels H hf ha v t).2.resolve_left (not_lt.mpr (hd.1 v t))
  refine ⟨hs,?_⟩
  intro v
  have ex (a : W.LabelsAt v) :
      ∃ c : ℂ, c ≠ 0 ∧ (W.ketAt f v a ≠ 0 → NormOne (c • W.ketAt f v a)) := by
    by_cases ht : W.ketAt f v a = 0
    · exact ⟨1,one_ne_zero,fun g => (g ht).elim⟩
    obtain ⟨c,hc,hu⟩ := normalize ht
    exact ⟨c,hc,fun _ => hu⟩
  choose c hc hu using ex
  refine ⟨c,hc,fun a hl => ⟨hu a hl,?_,?_⟩⟩
  · rintro ⟨t,i⟩
    have hp := Filtration.Positive.full_slot (W.grids v) (f v) a t i
      ((hs v t).full (W.grids v) t a hl)
    rw [reduced_scale]
    exact hp.smul (Slot.Array.scaled (hc a))
  rintro ⟨t,i⟩ s ht Y hY U
  obtain ⟨M,b,hb,hM,_,_,_,halt⟩ := h.cut H hf ha v (hs v) t i s ht hc hu
  obtain ⟨hlb,htb⟩ := hd.2 v t i s ht M b hb hM
  obtain ⟨e,he,G,_,hr⟩ := halt.resolve_left (not_lt.mpr hlb)
  have hx := hr.resolve_left (fun hz => htb e he ((Grid.split_drop i M e G).mp hz))
  have hp (b : W.LabelsAt v) (hb : W.ketAt f v b ≠ 0) :=
    Filtration.Positive.full_slot (W.grids v) (f v) b t i
      ((hs v t).full (W.grids v) t b hb)
  have he' (t : I v) := (h ⟨v,t⟩).1.sectors
  exact (hx a ((table_live (W.grids v) (f v) t i s he' ht a (hp a)).mpr hl)).bundle U

end Selection
end Sites

end Holant.Pauli

