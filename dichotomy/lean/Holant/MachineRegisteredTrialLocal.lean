import Holant.MachineRegisteredTrialVisitCovers
import Holant.MachineRegisteredTrialModel
import Holant.ClassicalRegisteredNamedCovers

/-! Alignment is used once per path. Both menu coverage and the actual entries of every row then use the same native spin and sector names. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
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

local notation "S" => (terminalData T G ρ e i₀ z)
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

omit [(x : X) → Fintype (J x)]

local notation "ν₀" => (model x).model.place
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D

local notation "pure₀" => heads.visitNumericalBond joint
local notation "live₀" => heads.visitCompressedLive joint

open ClassicalSum.Cycle ClassicalSum.Cycle.Transition

local notation "H₀" => (model x).model.restart.valid
local notation "name₀" => heads.routeBlockNames x

variable {p : X → ℕ} [∀ x,CharP (J x) (p x)]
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
  (path : Oracle.Tour.Path (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)))
  (history : Pauli.Sites.Selection.NumberedHistory ((model x).model.scan.Selection) (fun _ => rfl) path.steps)
  (aligned : ∀ i : Fin (path.steps+2),
    routeFormalEnd (model := model) x (history.site i) = Oracle.Transfer.Local.cyclePosition path i)

local notation "site₀" => (heads.routeSite bound (fun y s t a => tr₀ ⟨y,s,t,a⟩) x)
local notation "rows₀" => (heads.trialArithmeticRows joint bound pure₀ selected x large selectedStep path history aligned)
local notation "spin₀" => (history.namedSpinPassage name₀ H₀ hF₀
  (history.startLabel name₀ H₀) (history.stepLabel name₀ H₀ hF₀) rows₀ native₀)
local notation "pass₀" => ((spin₀).passage e₀ (ν₀).A.subtype (ν₀).reduce (θ x).toRingHom Subtype.val_injective)
local notation "vis₀" => (history.visitsOnLabels name₀ H₀ hF₀)

include measured in
theorem trial_local : (pass₀).Local := by
  have first : routeFormalEnd (model := model) x (history.site 0) = path.position 0 :=
    (aligned 0).trans (Oracle.Transfer.Local.cyclePosition_cast path 0)
  have anchor := heads.datum_anchor_covers joint x datum (history.site 0) first
  refine history.named_local_of_present_visits name₀ H₀ hF₀ rows₀ native₀ ν₀ (θ x).toRingHom
    (Data.TerminalAlphabet.labels heads.P ⟨x,(S x).formalWire (path.position 0)⟩)
    (fun i => (Data.TerminalAlphabet.visitBook x (path.position i)).entries)
    (Data.routeAnchor heads.routeTable e₀ x (path.position 0))
    (fun i labels => (tr₀ ⟨x,path.position i,path.position (finRotate _ i),labels⟩ :
      Option (Key d (Fintype.card (D × D)) (J x))))
    rfl (fun _ => rfl) anchor.1 anchor.2 ?_ ?_
  · intro i
    exact (heads.trial_visit_covers joint selected x large datum selectedStep measured
      (history.visit i) ((aligned i.castSucc).trans (Oracle.Transfer.Local.cyclePosition_cast path i))
      ((aligned i.succ).trans (Oracle.Transfer.Local.cyclePosition_succ path i))).1
  · intro i
    exact (heads.trial_visit_covers joint selected x large datum selectedStep measured
      (history.visit i) ((aligned i.castSucc).trans (Oracle.Transfer.Local.cyclePosition_cast path i))
      ((aligned i.succ).trans (Oracle.Transfer.Local.cyclePosition_succ path i))).2

theorem trial_enter (q : heads.PointBlocks x) :
    Option.Rel (pass₀).initial ((vis₀).enter (heads.trialLabels x bound q))
      (((site₀).data path).enter q) := by
  have first : routeFormalEnd (model := model) x (history.site 0) = path.position 0 :=
    (aligned 0).trans (Oracle.Transfer.Local.cyclePosition_cast path 0)
  exact heads.datum_anchor_chosen joint x datum (history.site 0) first bound q

include measured in
theorem trial_action (q : heads.PointBlocks x) (i : Fin (path.steps+1)) :
    Option.Rel ((pass₀).localRel i) ((vis₀).action i (heads.trialLabels x bound q))
      (((site₀).data path).action i q) := by
  exact heads.trial_visit_chosen joint selected x large datum selectedStep measured
    (history.visit i) ((aligned i.castSucc).trans (Oracle.Transfer.Local.cyclePosition_cast path i))
    ((aligned i.succ).trans (Oracle.Transfer.Local.cyclePosition_succ path i)) bound q

end Holant.Oracle.Modular.TerminalProjectors
