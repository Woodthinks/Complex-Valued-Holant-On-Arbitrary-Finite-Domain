import Holant.MachineRegisteredTrialPassages
import Holant.MachineRegisteredTrialPrefixes
import Holant.MachineRouteOpenWidth

/-! A nonempty numerical prefix lifts to an open physical history.
The last cyclic step is treated as an open step plus an anchor. -/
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
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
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

open ClassicalSum.Family

include large selectedStep measured in
theorem trial_limited (capacity : d*d*(Fintype.card (D × D))^4 ≤ w)
    (guide : Oracle.Tour.Guide ((S x).formalSize d) d) :
    (site₀).Limited guide w := by
  intro path proper permits i
  refine Nat.le_trans ?_ capacity
  let φ := (ν₀).A.subtype.comp (residueDomain (ν₀).reduce (θ x).toRingHom).subtype
  let res := residueRestrict (ν₀).reduce (θ x).toRingHom
  refine Oracle.Transfer.Local.limited_of_nonempty_prefix_passages
    (X := Empty) (φ := φ) (ρ := res) site₀ H₀ guide ?_ ?_ path proper permits i
  · intro path _ _ last initial options
    obtain ⟨history,aligned⟩ := heads.trial_prefix_history joint bound pure₀ selected x path
      last initial options
    have physical := heads.trial_prefix_passage joint selected x large datum selectedStep
      measured bound path last history aligned
    exact ⟨_,_,physical⟩
  · intro path _ _ initial options
    obtain ⟨history,aligned⟩ := heads.trial_cycle_history joint bound pure₀ selected x path
      initial options
    have physical := heads.trial_cycle_passage joint selected x large datum selectedStep
      measured bound path history aligned
    exact ⟨_,_,physical⟩

end Holant.Oracle.Modular.TerminalProjectors
