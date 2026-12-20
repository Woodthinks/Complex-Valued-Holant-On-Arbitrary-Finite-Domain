import Holant.MachineRegisteredTrialPure
import Holant.MachineRegisteredTrialSector
import Holant.ClassicalRouteChartFrame

/-! Physical data needed by the trial comparison. The local label tests use the common incidence layout, so the physical row may be replaced together with its spin frames. -/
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
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)


variable (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (x : X)

local notation "W₀" => (model x).model.scan.Selection
local notation "ν₀" => (model x).model.place
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D
local notation "read₀" => (Pauli.Route.Comparison.ofSpinFrames e₀ (ν₀).A.subtype (ν₀).reduce
  (θ x).toRingHom Subtype.val_injective).reads
local notation "pure₀" => heads.visitNumericalBond joint
local notation "live₀" => heads.visitCompressedLive joint

open ClassicalSum.Cycle ClassicalSum.Cycle.Transition

structure TrialDatum where
  f : Pauli.LocalKet (ports (G x)) (fun _ => D)
  flat : (W₀).Flat f
  live : ∀ (v : Fin (G x).vertices) (i j : (W₀).Positions v) (a : (W₀).LabelsAt v),
    live₀ (heads.physicalVisitRequest x ((W₀).point v a i) a j) ↔ (W₀).ketAt f v a ≠ 0
  paired : ∀ (v : Fin (G x).vertices) (i j : (W₀).Positions v) (a : (W₀).LabelsAt v)
    (c : ℂ) (r : Change.Ready (c • (W₀).ketAt f v a)),
    r.Bond i j → pure₀ (heads.physicalVisitRequest x ((W₀).point v a i) a j)
  frame : (W₀).Formal → Pauli.Route.SpinFrame D (Ω x)
  source : ∀ s,(frame s).1 = ((model x).playback.frame (model x).gauge s.1).complexSpin
  sector : ∀ u : (W₀).Point,
    let c := Pauli.Route.numberedGauge e₀ (frame (formalAt u)).1
    let b := Pauli.Route.numberedGauge e₀ (frame (formalAt u)).2
    Along ν₀ (c.U * ((W₀).pointSpace u).submatrix e₀ e₀ * c.V)
      (b.U * (heads.pointProjector x (heads.encodePoint x u)).map (θ x).toRingHom * b.V)

def ordinaryTrial (f : Pauli.LocalKet (ports (G x)) (fun _ => D)) (flat : (W₀).Flat f)
    (hLive : ∀ (v : Fin (G x).vertices) (i j : (W₀).Positions v) (a : (W₀).LabelsAt v),
      live₀ (heads.physicalVisitRequest x ((W₀).point v a i) a j) ↔ (W₀).ketAt f v a ≠ 0)
    (hBond : ∀ (v : Fin (G x).vertices) (i j : (W₀).Positions v) (a : (W₀).LabelsAt v)
      (c : ℂ) (r : Change.Ready (c • (W₀).ketAt f v a)),
      r.Bond i j → pure₀ (heads.physicalVisitRequest x ((W₀).point v a i) a j)) :
    heads.TrialDatum joint x where
  f := f
  flat := flat
  live := hLive
  paired := hBond
  frame s := ((model x).playback.frame (model x).gauge s.1).routeSpin
  source _ := rfl
  sector u := (heads.trial_point_sector x u).to_numbered_along e₀

def TrialMeasured (datum : heads.TrialDatum joint x) : Prop :=
  ∀ (v : Fin (G x).vertices) (i j : (W₀).Positions v) (_ : i ≠ j) (a : (W₀).LabelsAt v),
    let q := heads.physicalVisitRequest x ((W₀).point v a i) a j
    ∀ h : heads.visitOccupied live₀ q ∧ pure₀ q,
      read₀ (datum.frame ⟨⟨v,i.1⟩,i.2⟩) (datum.frame ((W₀).oppositeFormal (fun _ => rfl) ⟨⟨v,j.1⟩,j.2⟩))
        (((W₀).transition datum.f v i j a).submatrix ((e₀).prodCongr e₀) ((e₀).prodCongr e₀))
        (selected ⟨q,h⟩).2.2

end Holant.Oracle.Modular.TerminalProjectors
