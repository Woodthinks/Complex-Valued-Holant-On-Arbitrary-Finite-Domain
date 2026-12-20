import Holant.MachineRegisteredTrialLabels
import Holant.MachineRegisteredTrialExit
import Holant.ResidueTerminalVisitMenuCover

/-! Occurrence at an actual vertex is invariant under transport of its numbered rows. This gives both directions of the visit menu comparison. -/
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

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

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
local notation "ν₀" => (model x).model.place
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D
local notation "native₀" => ((book x).formalNativeSpinFrame (model x).playback (model x).gauge)
local notation "read₀" => (Pauli.Route.Comparison.ofSpinFrames e₀ (ν₀).A.subtype (ν₀).reduce
  (θ x).toRingHom Subtype.val_injective).reads
local notation "pure₀" => heads.visitNumericalBond joint
local notation "live₀" => heads.visitCompressedLive joint

open ClassicalSum.Cycle ClassicalSum.Cycle.Transition

local notation "H₀" => (model x).model.restart.valid
local notation "name₀" => heads.routeBlockNames x
local notation "hF₀" => (heads.bookInput_flat book x)

variable {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  (large : ∀ x,(Fintype.card D)^2 < p x)


local instance : NeZero d := ⟨Fintype.card_ne_zero⟩
local notation "idx₀" => ((e₀).prodCongr e₀)
local notation "tr₀" => (heads.visitCompiled live₀ pure₀ selected)
local notation "exit₀" => (trialExit (model := model) x)

variable (selectedStep : ∀ q,(selected q).1 = visitSource q.val ∧ (selected q).2.1 = visitTarget q.val ∧
    Pauli.Route.StepAt
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.start (visitSource q.val))
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.finish (visitTarget q.val)) (selected q).2.2)
  (measured : heads.TrialPureRead joint book selected x)


omit [(x : X) → Fintype (J x)] in
theorem trial_menu_rows (v : Fin (G x).vertices) (s t : End ((S x).formalSize d))
    (hs : ((S x).formalIncidence s).1 = v)
    {C : Type} (rel : C → Key d (Fintype.card (D × D)) (J x) → Prop)
    (physical : (W₀).LabelsAt v → Option C)
    (compare : ∀ a,Option.Rel rel (physical a) (tr₀ ⟨x,s,t,heads.trialVisitLabels x s v hs a⟩)) :
    (∀ labels ∈ (Data.TerminalAlphabet.visitBook x s).entries,∀ key,
      tr₀ ⟨x,s,t,labels⟩ = some key → ∃ a,Option.Rel rel (physical a) (some key)) ∧
    (∀ a key,physical a = some key → ∃ labels ∈ (Data.TerminalAlphabet.visitBook x s).entries,
      Option.Rel rel (some key) (tr₀ ⟨x,s,t,labels⟩)) := by
  subst v
  exact heads.visitCompiled_physical_covers joint pure₀ selected x s t rel physical compare


end Holant.Oracle.Modular.TerminalProjectors
