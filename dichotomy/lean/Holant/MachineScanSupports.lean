import Holant.MachineScanEntry
import Holant.MachineScanFlatten

/-! At any scanned vertex every distinct projected support is
recovered by the primal separator tests. -/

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

open Oracle.Chart.Images

variable {v : V} {K : Type} [Field K] {π : Place K}
  {x y : Config (Local I B v) → π.A}
  {T : W.selection.LabelsAt v → Matrix (Config (Local I B v)) (Config (Local I B v)) K}

include H hf h in
theorem supports (ha : N.Observes f n Z A R)
    (good : Filtration.Spectra.Good (Filtration.ReplayOp.Good π) (Mass.scan n Z))
    (hx : π.A.subtype ∘ x = f v) (hy : π.A.subtype ∘ y = star (f v))
    (t : I v) {p : ℕ} [CharP K p] (l : Fintype.card (B ⟨v,t⟩) < p)
    {P : Matrix (B ⟨v,t⟩) (B ⟨v,t⟩) K} (hp : Along π (N.active ⟨v,t⟩) P)
    (u : ∀ a, Along π (family (W.selection.E v) a) (T a)) :
    ∃ Q, Images.Scan (fun a => flat (readOne (Local I B v) t) (T a *ᵥ (π.reduce ∘ x))) P Q ∧
      ∃ S : Name (branchSupport (W.selection.E v) (f v) t) → Matrix (B ⟨v,t⟩) (B ⟨v,t⟩) K,
        (∀ i, Along π (named (branchSupport (W.selection.E v) (f v) t) i) (S i)) ∧
        Enumerates Q S := by
  have he (i : I v) := (h ⟨v,i⟩).1.sectors
  have hs (i : I v) : SupportOf (reduced (f v) (Change.Bundle.one (Local I B v) i))
      (∑ j, W.selection.E v i j) := (h ⟨v,i⟩).1.total.symm ▸ hf.supports v i
  have hb := (family_sectors he).bound.trans (hf.volume v)
  have hm := Mass.marginal_in H he (fun i => (h ⟨v,i⟩).1.gate) hs
    (hf.available v) (hf.spectra v) (fun i => hf.width ⟨v,i⟩) hb (hf.arity v)
  let M := branchSupport (W.selection.E v) (f v) t
  have ex (a : W.selection.LabelsAt v) :
      ∃ N, Along π (M a) N ∧
        Images.Range (flat (readOne (Local I B v) t) (T a *ᵥ (π.reduce ∘ x))) N := by
    have r := (hm a t).regular (G := Filtration.ReplayOp.Good π)
      (fun z hz => good z (Or.inl (Or.inr hz)))
    exact project_range (readOne (Local I B v) t) ((family_sectors he).adj a) (u a) hx hy r
      (powerAt_support (reduced_psd _ _))
  choose Q q g using ex
  have e := (h.labels H hf ha v t).1
  rw [← e.total] at hp
  have j : ∀ a, M a = 0 ∨ ∃ i, M a = named M i := by
    intro a
    by_cases z : M a = 0
    · exact .inl z
    exact .inr ⟨⟨Set.rangeFactorization M a,z⟩,rfl⟩
  obtain ⟨s,d⟩ := Images.sectors l e.sectors j
    (fun i => (named_exists i).imp fun _ h => h.symm) q hp g
  exact ⟨Q,s,d⟩

end Holant.Pauli.Sites.Scan
