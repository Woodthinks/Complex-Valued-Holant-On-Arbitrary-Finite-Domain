import Holant.MachineScanFramedIncidence
import Holant.MachineScanEntry
import Holant.MachineScanPrimalSpin
import Holant.ResidueEmpiricalProbe

/-! A cut from the geometric ledger can be read in a local spin frame.
A unitary scalar on its ket leaves all of the cut spectra unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart Oracle.Chart.Transfer
open Channel.Filtration Channel.Filtration.ReplayOp Descent
open Conditional Replay Slot Change Assembly Filtration.Spectra Slot.Array MatchedSpace
open scoped Classical Kronecker

variable {α C D V k : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype V] [Field k]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type}
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] {N : Sites S I (fun _ => D)}
  {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ}
  {A : Audience α D} {R : (Σ v,I v) → Placement α D D}
  {d n : ℕ} {Z : Set ℂ} {π : Place k} {W : N.Scan} {v : V} {t : I v}
  {i : (W.slot ⟨v,t⟩).U.L.I} {s : Finset (W.selection.Positions v)}
  {ht : (⟨t,i⟩ : W.selection.Positions v) ∉ s}
  {x y : (I v → D) → π.A} {c : ℂ}
  {P : Matrix D D k}
  {Q T U : Matrix ((I v → D) × (I v → D)) ((I v → D) × (I v → D)) k}

theorem Entry.observe_in_chart (H : Physical S) (hf : N.Prepared f n Z)
    (checked : W.selection.Scanned A R) (z : W.selection.FullAt f)
    (E : W.Entry A R f v t i s ht)
    (good : Filtration.Spectra.Good (Filtration.ReplayOp.Good π) (Mass.scan n Z))
    (hd : Fintype.card D ≤ d) (sep : Multiplicity.Distinct k d)
    (frame : I v → View ℂ D) (unitary : ∀ j,(frame j).Isometry)
    (hc : star c * c = 1)
    (hx : π.A.subtype ∘ x = (View.portProduct frame).g.val *ᵥ (c • f v))
    (hy : π.A.subtype ∘ y = star ((View.portProduct frame).g.val *ᵥ (c • f v)))
    (hp : Along π (Controlled.conj (frame t).g (N.active ⟨v,t⟩)) P)
    (hq : Along π (Controlled.conj ((View.portProduct frame).pair (View.portProduct frame)).g
      ((grid (W.selection.grids v)).gate ∅)) Q)
    (ha : Along π (Controlled.conj ((View.portProduct frame).pair (View.portProduct frame)).g
      ((grid (W.selection.grids v)).gate {⟨t,i⟩})) T)
    (hb : Along π (Controlled.conj ((View.portProduct frame).pair (View.portProduct frame)).g
      ((grid (W.selection.grids v)).gate s)) U) :
    ∃ D₀, Observed d (Purify.array (readOne (Local I (fun _ => D) v) t) Q T U (π.reduce ∘ x)) P D₀ ∧
      Along π (Controlled.conj ((frame t).pair (frame t)).g (Center.exchangeGate E.M)) D₀ ∧
      Along π (Controlled.conj ((frame t).pair (frame t)).g
        (Register.control (block E.M) (block E.M))) (D₀ * D₀) := by
  have hi : Fintype.card (W.selection.Positions v) ≤ n := by
    rw [Fintype.card_sigma]
    exact (Finset.sum_le_sum (fun j _ => (W.selection.item ⟨v,j⟩).capacity)).trans (hf.slots v)
  have fam := Mass.Scan.family_in (W.selection.grids v)
    (P := N.P v) (K := fun j => N.active ⟨v,j⟩)
    H (hf.available v) (fun j => (checked ⟨v,j⟩).1.toPanel)
    (fun j => (W.selection.item ⟨v,j⟩).gates)
    (hf.supports v) (z v) (hf.spectra v) (fun j => hf.width ⟨v,j⟩)
    (hf.arity v) (hf.volume v) (hf.square v) hi t i s ht
  have tests : Filtration.Spectra.Good (Filtration.ReplayOp.Good π) (Filtration.Spectra.tests n (Mass.tables n Z)) :=
    fun a ha => good a (Or.inr ha)
  let e := readOne (Local I (fun _ => D) v) t
  let F := (grid (W.selection.grids v)).gate {⟨t,i⟩}
  let B := (grid (W.selection.grids v)).gate s
  have phase : Purify.table e F B (c • f v) (family (W.selection.E v)) =
      Purify.table e F B (f v) (family (W.selection.E v)) :=
    Purify.table_phase e F B (f v) (family (W.selection.E v)) hc
  rw [Grid.empty] at hq
  rw [← E.labeled.total] at hp
  obtain ⟨p,hp,rfl⟩ := hp
  obtain ⟨q,hq,rfl⟩ := hq
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  exact Purify.retained_in_frames e fam.live
    (Filtration.Positive.gate_star _ _) (Filtration.Positive.gate_star _ _)
    (phase.symm ▸ fam) tests E.nonzero (phase.symm ▸ E.matrix)
    (View.portProduct frame) (frame t) (View.portProduct fun j : Other t => frame j.val)
    (View.portProduct_isometry _ unitary) (unitary t) (View.portProduct_isometry _ fun j => unitary j.val)
    (View.portProduct_split frame t) hq ha hb hx hy hp hd sep

end Holant.Pauli.Sites.Scan
