import Holant.MachineScanView

/-! The numerical test for one geometric cut witness, in arbitrary
computable coordinates on the primal data. -/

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
theorem Entry.run (z : W.selection.FullAt f)
    (E : W.Entry A R f v t i s ht)
    (hd : Fintype.card (B ⟨v,t⟩) ≤ d) (sep : Multiplicity.Distinct Ω d)
    (sq : Fintype.card (B ⟨v,t⟩)^2 < p)
    (ht' : (u.pair u).Holds π (algebraMap K Ω)
      ((grid (W.selection.grids v)).gate {⟨t,i⟩}) T)
    (hu : (u.pair u).Holds π (algebraMap K Ω) ((grid (W.selection.grids v)).gate s) U)
    (hg : (a.pair a).Holds π (algebraMap K Ω) ((W.slot ⟨v,t⟩).U.L.gate {i}) G) :
    ∃ M, Observed d (Purify.array w Q T U x) P M ∧
      (a.pair a).Holds π (algebraMap K Ω) (Center.exchangeGate E.M) M ∧
      (a.pair a).Holds π (algebraMap K Ω) (Register.control (block E.M) (block E.M)) (M * M) ∧
      (Fintype.card (W.slot ⟨v,t⟩).U.J < E.M.n ↔ F ≠ M * M) ∧
      (E.Strict ↔ F ≠ M * M ∨ signal F G M ≠ 0) := by
  obtain ⟨M,r,h₁,h₂⟩ := g.cut (F := Center.exchangeGate E.M)
    (G := Register.control (block E.M) (block E.M)) hP hQ ht' hu
    (fun _ _ _ _ => E.observe H hf h z good hd sep g.primal_eq g.dual_eq)
  refine ⟨M,r,h₁,h₂,?_⟩
  obtain ⟨L,l,e⟩ := hF
  obtain ⟨D,k,b⟩ := hg
  obtain ⟨V,j,c⟩ := h₁
  obtain ⟨R',q,t'⟩ := h₂
  have w : R' = V * V := (a.pair a).push_injective (by
    rw [← t',Matrix.map_mul,c,BasisMap.push_mul])
  subst R'
  rw [E.increases hp l q,E.strict_iff hp sq l k j q]
  simp [Ne,BasisMap.eq_iff e t',BasisMap.sig_iff e b c]

end Holant.Pauli.Sites.Scan
