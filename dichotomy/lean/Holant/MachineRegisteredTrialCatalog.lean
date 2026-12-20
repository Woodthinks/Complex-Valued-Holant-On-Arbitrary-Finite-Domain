import Holant.ProofSharing
import Holant.MachineRegisteredTrialLocal
import Holant.MachineRegisteredTrialAligned
import Holant.MachineRegisteredTrialReads
import Holant.ClassicalRegisteredNamedCatalog
import Holant.MachineFibreSupported

/-! The registered prefix trials for the measured contraction use the actual physical histories and the same native frames as the transfer comparison. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [decideJ : ∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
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

  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (x : X)

local notation "ν₀" => (model x).model.place
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D

local notation "pure₀" => heads.visitNumericalBond joint
local notation "live₀" => heads.visitCompressedLive joint

open ClassicalSum.Cycle ClassicalSum.Cycle.Transition

local notation "H₀" => (model x).model.restart.valid
local notation "name₀" => heads.routeBlockNames x

variable {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  (large : ∀ x,(Fintype.card D)^2 < p x)
  (datum : heads.TrialDatum joint x)

local notation "hF₀" => (datum.flat)
local notation "native₀" => (datum.frame)

local instance : NeZero d := ⟨Fintype.card_ne_zero⟩
local notation "tr₀" => (heads.visitCompiled live₀ pure₀ selected)

variable (selectedStep : ∀ q,(selected q).1 = visitSource q.val ∧ (selected q).2.1 = visitTarget q.val ∧
    Pauli.Route.StepAt
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.start (visitSource q.val))
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.finish (visitTarget q.val)) (selected q).2.2)
  (measured : heads.TrialMeasured joint selected x datum)

variable {w : ℕ} (bound : Fintype.card D ≤ w)
  (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (guide : Guide (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)) (Fintype.card D))

local notation "site₀" => (heads.routeSite bound (fun y s t a => tr₀ ⟨y,s,t,a⟩) x)
local notation "π₀" => (Oracle.Chart.Transfer.numberedRegroup e₀)
local notation "lines₀" => (Data.TerminalLineAlphabet.sort (l := d^2) heads.P heads.pointCount width x)

attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq Pauli.Route.sumFintype

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1100000 in
include large selectedStep measured in
theorem trial_catalog :
    ∀ (limited : (heads.routeSite bound (fun y s t a => tr₀ ⟨y,s,t,a⟩) x).Limited guide w)
      (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
      (line : heads.PointOrder x) (codes : heads.DirectCodes x),
    heads.TrialCatalog x pop line codes bound width site₀ guide π₀ limited := by
  as_shared_lemma =>
    -- The numbered histories use classical equality on the coefficient
    -- field. Transport the panel to that decision procedure first.
    have hdec : decideJ = (fun (y : X) (a b : J y) => Classical.propDecidable (a = b)) :=
      Subsingleton.elim _ _
    subst decideJ
    intro limited pop line codes inhabited
    have histories := heads.trial_aligned joint bound pure₀ selected x guide π₀ inhabited
    let path := fun q => (histories q).choose
    have aligned := fun q => (histories q).choose_spec.1
    have returns := fun q => (histories q).choose_spec.2
    let rows := fun q => heads.trialArithmeticRows joint bound pure₀ selected x large selectedStep
      (guide.routeAt q) (path q) (aligned q)
    let localRows := fun q => heads.trial_local joint selected x large datum selectedStep measured bound
      (guide.routeAt q) (path q) (aligned q)
    refine Pauli.Sites.Selection.named_trials (W := (model x).model.scan.Selection)
      (he := fun _ => rfl) (f := datum.f) site₀ lines₀ guide limited ν₀ (θ x).toRingHom
      name₀ H₀ hF₀ path rows native₀ (heads.physicalCatalog x) (heads.permutedCatalog x pop line codes)
      (heads.trialLabels x bound)
      (heads.trial_label_reads x pop line codes bound width site₀ guide π₀ limited)
      localRows returns ?_ ?_ ?_ ?_
    · intro q
      exact heads.trialTerminalModel joint bound pure₀ selected x large selectedStep
        (guide.routeAt q) (path q) (aligned q) hF₀ native₀ datum.source (returns q) (localRows q)
    · exact Data.TerminalAlphabet.independent_supported heads.P bound heads.routeTable e₀
        (fun y s t a => tr₀ ⟨y,s,t,a⟩) x
    · intro q a
      exact heads.trial_enter joint selected x large datum selectedStep bound
        (guide.routeAt q) (path q) (aligned q) a
    · intro q a i
      exact heads.trial_action joint selected x large datum selectedStep measured bound
        (guide.routeAt q) (path q) (aligned q) a i

end Holant.Oracle.Modular.TerminalProjectors
