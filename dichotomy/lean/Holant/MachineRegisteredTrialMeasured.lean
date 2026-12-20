import Holant.MachineRegisteredTrialPhase
import Holant.ResiduePhaseTest
import Holant.ResiduePhaseSlotTurn
import Holant.ResidueEmpiricalPlayback

/-! The physical comparison uses the dual frame of the second incidence.
The same test on hit rows alone gives registered-line transfer. -/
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

omit [(x : X) → Fintype (J x)]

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

local notation "idx" => Pauli.Sites.Selection.matrixAlphabet D
local notation "run" => ((n₀).scan.r.updated (n₀).scan.adjusted)
local notation "read₀" => (Pauli.Route.Comparison.ofSpinFrames idx (n₀).place.A.subtype
  (n₀).place.reduce (θ x).toRingHom Subtype.val_injective).reads
local notation "P₀" => (model x).playback
local notation "g₀" => (model x).gauge

include book large in
theorem physical_measured (v : Fin (G x).vertices) (i j : (W₀).Positions v)
    (a : (W₀).LabelsAt v)
    (h : let q := heads.physicalVisitRequest x ((W₀).point v a i) a j
         heads.visitOccupied live₀ q ∧ pure₀ q)
    (test : VisitBranch.MeasuredRow (model := model) (θ := θ) x
      (selected ⟨heads.physicalVisitRequest x ((W₀).point v a i) a j,h⟩) v a i j t) :
    read₀ ((P₀).frame g₀ ⟨v,i.1⟩).routeSpin
      ((P₀).frame g₀ ((n₀).restart.sites.σ ⟨v,j.1⟩)).routeSpin
      (((W₀).transition (run t) v i j a).submatrix ((idx).prodCongr idx) ((idx).prodCongr idx))
      (selected ⟨heads.physicalVisitRequest x ((W₀).point v a i) a j,h⟩).2.2 := by
  obtain ⟨c,r,bond⟩ := heads.phase_visit_ready joint book x large t v i j a h
  rw [(P₀).frame_paired g₀ ⟨v,j.1⟩,ChartFrame.dual_spin]
  exact test c r bond

theorem phase_measured
    (rows : ∀ (v : Fin (G x).vertices) (i j : (W₀).Positions v) (_ : i ≠ j) (a : (W₀).LabelsAt v),
      let q := heads.physicalVisitRequest x ((W₀).point v a i) a j
      ∀ h : heads.visitOccupied live₀ q ∧ pure₀ q,
        VisitBranch.MeasuredRow (model := model) (θ := θ) x (selected ⟨q,h⟩) v a i j t) :
    heads.TrialMeasured joint selected x (heads.phaseTrial joint book x large t) := by
  intro v i j different a q h
  have measured := heads.physical_measured joint book selected x large t v i j a h
    (rows v i j different a h)
  exact measured

include large in
theorem book_line_read
    (rows : ∀ (v : Fin (G x).vertices) (i j : (W₀).Positions v) (_ : i ≠ j) (a : (W₀).LabelsAt v),
      (W₀).hit f₀ ((W₀).point v a i) →
      let q := heads.physicalVisitRequest x ((W₀).point v a i) a j
      ∀ h : heads.visitOccupied live₀ q ∧ pure₀ q,
        VisitBranch.MeasuredRow (model := model) (θ := θ) x (selected ⟨q,h⟩) v a i j (book x).original) :
    heads.TrialLineRead joint book selected x := by
  intro v i j different a hit q h
  have measured := heads.physical_measured joint book selected x large (book x).original v i j a h
    (rows v i j different a hit h)
  exact measured

end Holant.Oracle.Modular.TerminalProjectors
