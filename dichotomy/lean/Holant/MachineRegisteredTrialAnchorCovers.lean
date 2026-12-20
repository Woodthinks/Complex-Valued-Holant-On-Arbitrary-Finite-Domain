import Holant.MachineRegisteredTrialAnchors
import Holant.MachineRegisteredTrialLabels
import Holant.ResidueTerminalAnchorMenuCover

/-! The anchor at an aligned endpoint is covered in both directions and its attached row is the global block assignment. -/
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

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N E) (z x).2}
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


variable (a : (model x).model.scan.Selection.Formal)
  {s : End (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D))}
  (hs : routeFormalEnd (model := model) x a = s)

local notation "rel₀" => Transferred (read₀ (native₀ a) (native₀ a))
local notation "row₀" => (namedAnchor name₀ H₀ a)

include large hs

omit [(x : X) → Fintype (J x)] [∀ x,CharP (J x) (p x)] in
theorem trial_anchor_covers :
    (∀ j ∈ Data.TerminalAlphabet.labels heads.P ⟨x,(S x).formalWire s⟩,
      ∀ key,Data.routeAnchor heads.routeTable e₀ x s j = some key →
      ∃ u,Option.Rel rel₀ ((row₀).key u) (some key)) ∧
    (∀ u key,(row₀).key u = some key → ∃ j ∈
      Data.TerminalAlphabet.labels heads.P ⟨x,(S x).formalWire s⟩,
      Option.Rel rel₀ (some key) (Data.routeAnchor heads.routeTable e₀ x s j)) := by
  subst s
  exact heads.routeAnchor_physical_covers x a rel₀ (row₀).key (heads.trial_anchor_read book x large a)

omit [(x : X) → Fintype (J x)] [∀ x,CharP (J x) (p x)] in
theorem trial_anchor_chosen {w : ℕ} (bound : d ≤ w) (q : heads.PointBlocks x) :
    Option.Rel rel₀ ((row₀).key (heads.trialLabels x bound q a.1))
      (Data.routeAnchor heads.routeTable e₀ x s
        (Data.TerminalAlphabet.selected heads.P (h := bound) x q ((S x).formalWire s))) := by
  subst s
  rw [← heads.trial_anchor_label x bound a q]
  exact heads.trial_anchor_read book x large a _


end Holant.Oracle.Modular.TerminalProjectors
