import Holant.MachineRegisteredTrialCoverage
import Holant.MachineRegisteredTrialVisitCovers

/-! Physical comparison of the unmarked anchor and visit menus. -/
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

theorem trial_anchor_matches (a : (W₀).Formal) {s : End ((S x).formalSize d)}
    (hs : routeFormalEnd (model := model) x a = s) :
    Pauli.Route.MenuMatches (Transferred (read₀ (native₀ a) (native₀ a)))
      (namedAnchor name₀ H₀ a).keys ((site₀).initial s) := by
  have cover := heads.datum_anchor_covers joint x datum a hs
  exact Pauli.Route.MenuMatches.of_present _ (namedAnchor name₀ H₀ a).key
    (Data.TerminalAlphabet.labels heads.P ⟨x,(S x).formalWire s⟩)
    (Data.routeAnchor heads.routeTable e₀ x s) cover

include large selectedStep measured in
theorem trial_visit_matches {a b' : (W₀).Formal}
    (visit : NumberedVisit W₀ (fun _ => rfl) a b')
    {s t : End ((S x).formalSize d)}
    (hs : routeFormalEnd (model := model) x a = s) (ht : routeFormalEnd (model := model) x b' = t) :
    Pauli.Route.MenuMatches (Transferred (read₀ (native₀ a) (native₀ b')))
      (visit.named name₀ H₀ hF₀).keys ((site₀).options s t) := by
  have cover := heads.trial_visit_covers joint selected x large datum selectedStep measured visit hs ht
  exact Pauli.Route.MenuMatches.of_present (Transferred (read₀ (native₀ a) (native₀ b'))) (visit.named name₀ H₀ hF₀).key
    (Data.TerminalAlphabet.visitBook x s).entries
    (fun labels => (tr₀ ⟨x,s,t,labels⟩ : Option (Key d (Fintype.card (D × D)) (J x)))) cover

end Holant.Oracle.Modular.TerminalProjectors
