import Holant.MachineRegisteredTrialMenus
import Holant.ResidueTerminalCycleOpenArithmetic

/-! Open physical prefixes and one complete cycle bound every schedule
position. The final menu in each comparison is an ordinary anchor. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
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

local notation "W₀" => (model x).model.scan.Selection

local notation "ν₀" => (model x).model.place
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D

local notation "read₀" => (Pauli.Route.Comparison.ofSpinFrames e₀ (ν₀).A.subtype (ν₀).reduce
  (θ x).toRingHom Subtype.val_injective).reads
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

local notation "site₀" => (heads.routeSite bound (fun y s t a => tr₀ ⟨y,s,t,a⟩) x)

private theorem cycle_option {A I L : Type} {n b c : ℕ}
    (D₀ : Oracle.Transfer.Local A I n b c L) (path : Oracle.Tour.Path n) (i : Fin (path.steps+1)) :
    (D₀.cycleOpenData path).options i.castSucc =
      D₀.options (path.position i) (path.position (finRotate _ i)) := by
  simp [Oracle.Transfer.Local.cycleOpenData,Nat.le_of_lt_succ i.isLt]

private theorem cycle_anchor {A I L : Type} {n b c : ℕ}
    (D₀ : Oracle.Transfer.Local A I n b c L) (path : Oracle.Tour.Path n) :
    (D₀.cycleOpenData path).options (Fin.last (path.steps+1)) = D₀.initial (path.position 0) := by
  simp [Oracle.Transfer.Local.cycleOpenData]

variable (path : Oracle.Tour.Path (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)))

include measured in
theorem trial_prefix_passage (last : Fin (path.steps+1))
    (history : OpenNumberedHistory W₀ (fun _ => rfl) last.val)
    (aligned : ∀ i : Fin (last.val+1),routeFormalEnd (model := model) x (history.site i) =
      path.position ⟨i.val,by omega⟩) :
    let rows := heads.openArithmeticRows joint large bound pure₀ selected selectedStep x
      path last history aligned
    ((history.spinPassage name₀ H₀ hF₀ rows native₀).passage e₀ (ν₀).A.subtype
      (ν₀).reduce (θ x).toRingHom Subtype.val_injective).Local := by
  intro rows
  apply history.local_of_key_matches name₀ H₀ hF₀ rows native₀ ν₀ (θ x).toRingHom
  · exact heads.trial_anchor_matches joint selected x datum bound _ (aligned 0)
  · intro i
    rw [Oracle.Transfer.Local.openData_real_option]
    exact heads.trial_visit_matches joint selected x large datum selectedStep measured bound
      (history.visit i) (aligned i.castSucc) (aligned i.succ)
  · rw [Oracle.Transfer.Local.openData_last_option]
    exact heads.trial_anchor_matches joint selected x datum bound _ (aligned (Fin.last _))

include measured in
theorem trial_cycle_passage
    (history : OpenNumberedHistory W₀ (fun _ => rfl) (path.steps+1))
    (aligned : ∀ i : Fin (path.steps+2),routeFormalEnd (model := model) x (history.site i) =
      Oracle.Transfer.Local.cyclePosition path i) :
    let rows := heads.cycleOpenArithmeticRows joint large bound pure₀ selected selectedStep x
      path history aligned
    ((history.spinPassage name₀ H₀ hF₀ rows native₀).passage e₀ (ν₀).A.subtype
      (ν₀).reduce (θ x).toRingHom Subtype.val_injective).Local := by
  intro rows
  apply history.local_of_key_matches name₀ H₀ hF₀ rows native₀ ν₀ (θ x).toRingHom
  · have first : routeFormalEnd (model := model) x (history.site 0) = path.position 0 :=
      (aligned 0).trans (Oracle.Transfer.Local.cyclePosition_cast path 0)
    exact heads.trial_anchor_matches joint selected x datum bound _ first
  · intro i
    rw [cycle_option]
    exact heads.trial_visit_matches joint selected x large datum selectedStep measured bound
      (history.visit i) ((aligned i.castSucc).trans (Oracle.Transfer.Local.cyclePosition_cast path i))
      ((aligned i.succ).trans (Oracle.Transfer.Local.cyclePosition_succ path i))
  · rw [cycle_anchor]
    exact heads.trial_anchor_matches joint selected x datum bound _
      ((aligned (Fin.last _)).trans (Oracle.Transfer.Local.cyclePosition_last path))

end Holant.Oracle.Modular.TerminalProjectors
