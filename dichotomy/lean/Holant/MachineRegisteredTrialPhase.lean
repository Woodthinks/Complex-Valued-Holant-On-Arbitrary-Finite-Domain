import Holant.MachineRegisteredTrialBook
import Holant.ResiduePhaseRow
import Holant.MachineFibreLinePlain

/-! A simultaneous change of the phase directions keeps every incidence
and spectator label. The live and bond tests use the same physical book. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  (book : ∀ x,UniformNormalMenus.NormalBook (model x).model)

  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (x : X)

local notation "W₀" => (model x).model.scan.Selection
local notation "f₀" => heads.bookInput book x
local notation "pure₀" => heads.visitNumericalBond joint
local notation "live₀" => heads.visitCompressedLive joint

open ClassicalSum.Cycle ClassicalSum.Cycle.Transition

variable {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  (large : ∀ x,(Fintype.card D)^2 < p x)

local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

local notation "n₀" => (model x).model
variable (t : ∀ v,Channel.Filtration.Local.Directions ((model x).model.scan.r.localDirections v))

def phaseTrial : heads.TrialDatum joint x :=
  heads.ordinaryTrialOfBook joint book x large ((n₀).scan.r.updated (n₀).scan.adjusted t)
    ((n₀).scan.flat t)
    (fun v a => by
      have h := (n₀).phaseProductChange t (book x).original v a
      exact not_congr ⟨h.zero,h.symmetric.zero⟩)
    (fun v a i j _ _ r s => ((n₀).phase_bond t (book x).original v a r s i j).mp)

include book large in
omit [(x : X) → Fintype (J x)] in
theorem phase_visit_ready (v : Fin (G x).vertices)
    (i j : (W₀).Positions v) (a : (W₀).LabelsAt v)
    (h : let q := heads.physicalVisitRequest x ((W₀).point v a i) a j
         heads.visitOccupied live₀ q ∧ pure₀ q) :
    ∃ c : ℂ,∃ r : Change.Ready (c • (W₀).ketAt
      ((n₀).scan.r.updated (n₀).scan.adjusted t) v a), r.Bond i j := by
  let u := (W₀).point v a i
  have occ : (W₀).ketAt f₀ v a ≠ 0 :=
    (heads.physicalVisitRequest_live_iff joint book x u a j).mp h.1.2
  let block := (book x).physicalBlock v ⟨a,occ⟩
  have paired := (heads.physicalVisitRequest_bond_match joint book x u a _ block.ready j
    (large x)).mp h.2
  have changed := (n₀).phaseProductChange t (book x).original v a
  obtain ⟨c,_,ready⟩ := ((n₀).scan.flat t).ready v
  have r := ready a (fun hz => occ (changed.zero hz))
  exact ⟨_,r,((n₀).phase_bond t (book x).original v a r block.ready i j).mpr paired⟩

omit [(x : X) → Fintype (J x)] in
theorem trial_line_read_of_measured
    (read : heads.TrialMeasured joint selected x
      (heads.phaseTrial joint book x large (book x).original)) :
    heads.TrialLineRead joint book selected x := by
  intro v i j different a _ q h
  exact read v i j different a h

end Holant.Oracle.Modular.TerminalProjectors
