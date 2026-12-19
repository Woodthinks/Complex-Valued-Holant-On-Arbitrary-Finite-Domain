import Holant.MachineScanGrowth

/-! The numerical test for label growth at a chosen incidence. -/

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
  {K Ω X Y J : Type} [Field K] [Field Ω] [Algebra K Ω]
  [Fintype X] [Fintype Y] [Fintype J] [DecidableEq X] [DecidableEq Y] [DecidableEq J]
  {p d : ℕ} [CharP Ω p] {π : Place Ω}
  {x : X → K} {a : BasisMap (B ⟨v,t⟩) Y Ω}
  {u : BasisMap (Config (Local I B v)) X Ω} {w : X ≃ Y × J}
  {P : Matrix Y Y K} {Q T U : Matrix (X × X) (X × X) K}
  {F G : Matrix (Y × Y) (Y × Y) K}
  (g : LocalView π (f v) x u a (readOne (Local I B v) t) w)
  (good : Filtration.Spectra.Good (Filtration.ReplayOp.Good π) (Mass.scan n Z))
  (hp : Fintype.card (B ⟨v,t⟩) < p)
  (hP : a.Holds π (algebraMap K Ω) (N.active ⟨v,t⟩) P)
  (hQ : (u.pair u).Holds π (algebraMap K Ω) ((grid (W.selection.grids v)).gate ∅) Q)
  (hF : (a.pair a).Holds π (algebraMap K Ω) ((W.slot ⟨v,t⟩).U.L.gate ∅) F)

include H hf h g good hp hP hQ hF in
theorem label_run [Fintype K] (ha : N.Observes f n Z A R) (large : n < p) :
    ∃ M, Nonempty (LabelData n w Ω Q x P M) ∧
      (a.pair a).Holds π (algebraMap K Ω)
        (Register.control (named (branchSupport (W.selection.E v) (f v) t))
          (named (branchSupport (W.selection.E v) (f v) t))) M ∧
      (W.More f ⟨v,t⟩ ↔ F ≠ M) := by
  rw [Grid.empty] at hQ
  have w₀ (i : I v) := (h ⟨v,i⟩).1.sectors
  have b := (h.labels H hf ha v t).1.total
  obtain ⟨M,r,e⟩ := g.labels (E := family (W.selection.E v))
    (hf.volume v) large (family_sectors w₀) b hP hQ
    (fun _ _ h₀ h₁ => supports H hf h ha good g.primal_eq g.dual_eq t hp h₀ h₁)
  refine ⟨M,r,e,?_⟩
  obtain ⟨L,l,j⟩ := hF
  obtain ⟨D',k,c⟩ := e
  rw [more_iff H hf h ha hp l k]
  exact not_congr (BasisMap.eq_iff j c)

end Holant.Pauli.Sites.Scan
