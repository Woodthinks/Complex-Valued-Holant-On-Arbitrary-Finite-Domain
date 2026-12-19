import Holant.MachineScanFramedLabel
import Holant.MachineScanTrial

/-! The two numerical probes use the same local changes of basis as the
actual input. Their strictness is invariant under that change. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Scan
open Matrix Channel Cook.Directed Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.Images
open Channel.Filtration Channel.Filtration.ReplayOp Descent
open Conditional Replay Slot Change Assembly Filtration.Spectra Slot.Array MatchedSpace
open scoped Classical Kronecker

variable {α C D V K Ω : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype V] [Field K] [Field Ω] [Algebra K Ω]
  {G : Bundle C} {S : Set (Gate G D)} {I : V → Type}
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] {N : Sites S I (fun _ => D)}
  {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ}
  {A : Audience α D} {R : (Σ v,I v) → Placement α D D}
  {d n p : ℕ} [CharP Ω p] {Z : Set ℂ} {π : Place Ω} {W : N.Scan} {v : V} {t : I v}
  {x : I v → D} {z : (I v → D) → K} {c : ℂ}
  {P : Matrix D D K}
  {Q T U : Matrix ((I v → D) × (I v → D)) ((I v → D) × (I v → D)) K}
  {F B : Matrix (D × D) (D × D) K}
  {a : BasisMap D D Ω} {u : BasisMap (I v → D) (I v → D) Ω}

variable (H : Physical S) (hf : N.Prepared f n Z)
  (checked : W.selection.Scanned A R)
  (good : Filtration.Spectra.Good (Filtration.ReplayOp.Good π) (Mass.scan n Z))
  (frame : I v → View ℂ D) (unitary : ∀ j,(frame j).Isometry)
  (hc : star c * c = 1)
  (g : LocalView π ((View.portProduct frame).g.val *ᵥ (c • f v)) z u a
    (readOne (Local I (fun _ => D) v) t) (readOne (Local I (fun _ => D) v) t))

variable (hP : a.Holds π (algebraMap K Ω) (Controlled.conj (frame t).g (N.active ⟨v,t⟩)) P)
  (hQ : (u.pair u).Holds π (algebraMap K Ω)
    (Controlled.conj ((View.portProduct frame).pair (View.portProduct frame)).g
      ((grid (W.selection.grids v)).gate ∅)) Q)
  (hF : (a.pair a).Holds π (algebraMap K Ω)
    (Controlled.conj ((frame t).pair (frame t)).g ((W.slot ⟨v,t⟩).U.L.gate ∅)) F)

include H hf checked good unitary hc g hP hQ hF in
theorem label_run_in_chart [Fintype K] (ha : N.Observes f n Z A R)
    (large : n < p) (hp : Fintype.card D < p) :
    ∃ M, Nonempty (LabelData n (readOne (Local I (fun _ => D) v) t) Ω Q z P M) ∧
      (a.pair a).Holds π (algebraMap K Ω)
        (Controlled.conj ((frame t).pair (frame t)).g
          (Register.control (named (branchSupport (W.selection.E v) (f v) t))
            (named (branchSupport (W.selection.E v) (f v) t)))) M ∧
      (W.More f ⟨v,t⟩ ↔ F ≠ M) := by
  let V₀ := View.portProduct frame
  let R₀ := (checked.labels H hf ha v t).1
  have old := (View.portProduct_isometry _ unitary).sectors
    (family_sectors fun j => (checked ⟨v,j⟩).1.sectors)
  rw [Grid.empty,V₀.control_change] at hQ
  have total : (∑ j, Controlled.conj (frame t).g
      (named (branchSupport (W.selection.E v) (f v) t) j)) =
        Controlled.conj (frame t).g (N.active ⟨v,t⟩) := by
    simp only [Controlled.conj,Matrix.sum_mul,Matrix.mul_sum,← R₀.total]
  obtain ⟨M,data,hM⟩ := g.labels (hf.volume v) large old total hP hQ
    (fun _ _ h₀ h₁ => supports_in_chart H hf checked ha good frame unitary hc
      g.primal_eq g.dual_eq hp h₀ h₁)
  rw [← (frame t).control_change] at hM
  refine ⟨M,data,hM,?_⟩
  obtain ⟨L,hL,e⟩ := hF
  obtain ⟨Q',hQ',h⟩ := hM
  exact (more_iff_in_view H hf checked ha hp (frame t) (unitary t) hL hQ').trans
    (not_congr (BasisMap.eq_iff e h))

variable {i : (W.slot ⟨v,t⟩).U.L.I} {s : Finset (W.selection.Positions v)}
  {ht : (⟨t,i⟩ : W.selection.Positions v) ∉ s}

include H hf checked good unitary hc g hP hQ hF in
theorem Entry.cut_run_in_chart (full : W.selection.FullAt f)
    (E : W.Entry A R f v t i s ht)
    (hd : Fintype.card D ≤ d) (sep : Multiplicity.Distinct Ω d)
    (hp : Fintype.card D < p) (sq : Fintype.card D ^ 2 < p)
    (hT : (u.pair u).Holds π (algebraMap K Ω)
      (Controlled.conj ((View.portProduct frame).pair (View.portProduct frame)).g
        ((grid (W.selection.grids v)).gate {⟨t,i⟩})) T)
    (hU : (u.pair u).Holds π (algebraMap K Ω)
      (Controlled.conj ((View.portProduct frame).pair (View.portProduct frame)).g
        ((grid (W.selection.grids v)).gate s)) U)
    (hB : (a.pair a).Holds π (algebraMap K Ω)
      (Controlled.conj ((frame t).pair (frame t)).g ((W.slot ⟨v,t⟩).U.L.gate {i})) B) :
    ∃ M, Observed d (Purify.array (readOne (Local I (fun _ => D) v) t) Q T U z) P M ∧
      (a.pair a).Holds π (algebraMap K Ω)
        (Controlled.conj ((frame t).pair (frame t)).g (Center.exchangeGate E.M)) M ∧
      (a.pair a).Holds π (algebraMap K Ω)
        (Controlled.conj ((frame t).pair (frame t)).g (Register.control (block E.M) (block E.M))) (M * M) ∧
      (Fintype.card (W.slot ⟨v,t⟩).U.J < E.M.n ↔ F ≠ M * M) ∧
      (E.Strict ↔ F ≠ M * M ∨ signal F B M ≠ 0) := by
  obtain ⟨M,r,h₁,h₂⟩ := g.cut hP hQ hT hU
    (fun _ _ _ _ => E.observe_in_chart H hf checked full good hd sep frame unitary hc g.primal_eq g.dual_eq)
  refine ⟨M,r,h₁,h₂,?_⟩
  obtain ⟨L,l,e⟩ := hF
  obtain ⟨D,k,b⟩ := hB
  obtain ⟨V,j,c'⟩ := h₁
  obtain ⟨W',q,t'⟩ := h₂
  have eW : W' = V * V := (a.pair a).push_injective (by
    rw [← t',Matrix.map_mul,c',BasisMap.push_mul])
  subst W'
  rw [E.increases_in_view hp (frame t) (unitary t) l q,
    E.strict_in_view hp sq (frame t) (unitary t) l k j q]
  simp [Ne,BasisMap.eq_iff e t',BasisMap.sig_iff e b c']

end Holant.Pauli.Sites.Scan
