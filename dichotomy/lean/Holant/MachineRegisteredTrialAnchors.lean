import Holant.MachineRegisteredTrialPure
import Holant.MachineRegisteredTrialSector
import Holant.MachineRegisteredTrialNativeSector
import Holant.ClassicalRouteVisitComparison
import Holant.ResidueTerminalAnchorStep

/-! The physical sector and its arithmetic projector have one common lift in the native spin frame. This also matches every named anchor. -/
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


include large

omit [(x : X) → Fintype (J x)] [∀ (x : X), CharP (J x) (p x)] in
theorem trial_point_along (u : (W₀).Point) :
    let frame := native₀ (formalAt u)
    let c := Pauli.Route.numberedGauge e₀ frame.1
    let b := Pauli.Route.numberedGauge e₀ frame.2
    Along ν₀ (c.U * ((W₀).pointSpace u).submatrix e₀ e₀ * c.V)
      (b.U * (heads.pointProjector x (heads.encodePoint x u)).map (θ x).toRingHom * b.V) := by
  have small : d < p x := by nlinarith [large x]
  exact (model x).playback.actual_port_native_sector (model x).gauge small (formalAt u) u.2.1
    ((book x).formalSectorNativeUnit (formalAt u)) (heads.trial_point_sector x u) e₀

omit [(x : X) → Fintype (J x)] [∀ (x : X), CharP (J x) (p x)] in
theorem trial_anchor_read (s : (W₀).Formal) (j : ((W₀).item s.1).J) :
    Option.Rel (Transferred (read₀ (native₀ s) (native₀ s)))
      ((namedAnchor name₀ H₀ s).key j)
      (Data.routeAnchor heads.routeTable e₀ x (routeFormalEnd (model := model) x s) (name₀ s j)) := by
  have live : Data.routeProjector heads.routeTable e₀ x (routeFormalEnd (model := model) x s)
      (name₀ s j) ≠ 0 := (heads.encodePoint_present x (pointAt s j)).2
  rw [namedAnchor_key,namedProjections,Pauli.Route.padSectors_name,Data.routeAnchor,ite_eq_right live]
  apply Option.Rel.some
  refine ⟨rfl,rfl,?_⟩
  have a := heads.trial_point_along book x large (pointAt s j)
  exact Pauli.Route.Comparison.pure_visit (ν := ν₀) (j := (θ x).toRingHom) e₀
    (native₀ s) (native₀ s) a a


end Holant.Oracle.Modular.TerminalProjectors
