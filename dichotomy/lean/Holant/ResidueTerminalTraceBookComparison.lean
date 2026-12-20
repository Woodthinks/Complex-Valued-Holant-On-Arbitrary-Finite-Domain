import Holant.ResiduePhaseWeightedColumn
import Holant.SharedTheorem
import Holant.MachineRouteGaugePullbackCompose
import Holant.ResidueTerminalTracePureComparison
import Holant.ResidueTerminalTracePairAlong
import Holant.ClassicalRoutePureGaugeComparison
import Holant.ResidueTerminalVisitBranchPure
import Holant.ResidueTerminalVisitSourceSlot
import Holant.ResidueTerminalVisitTargetSlot
import Holant.ResidueTerminalVisitPhysicalPair
import Holant.ResidueTerminalVisitExpandedGauge

/-! The data used to construct a pure numerical key, retained together
with the physical row, selected slice and product gauge. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Oracle.Transfer Descent Many.Restart Pauli Pauli.Sites.Selection Change UniformNormalMenus
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := bookPalette D b M N) (E := bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
attribute [local instance] VisitBranch.letterNonempty
variable [∀ x,Algebra (J x) (Ω x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x) (small : ∀ x,(Fintype.card D) < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)

local notation "Z" => (PureInput heads joint t)
local notation "q" => (fun z : Z => z.val.val.val.val)
local notation "root" => (fun z : Z => (q z).origin)
local notation "site" => (fun z : Z => (((S (root z)).formalIncidence (q z).start).1))
local notation "W" => (fun z : Z => (model (root z)).model.scan.Selection)
local notation "i" => (sourceAxis heads joint t first)
local notation "j" => (targetAxis heads joint t first)

variable (different : (sourceAxis heads joint t first) ≠ (targetAxis heads joint t first)) (align : Letter (D := D) t (sourceAxis heads joint t first) ≃ Letter (D := D) t (targetAxis heads joint t first))

variable {heads joint large small t first different align}

local notation "box" => Fintype.card (D × D)
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 2200000 in
/- A traced native pair may be changed to book coordinates while
keeping the searched key and both endpoint frames fixed. -/
shared_theorem PureKeyTrace.book_pure_comparison
    (agree : ∀ x,(algebraMap (J x) (Ω x)) = (θ x).toRingHom)
    (z : Z) (key : Key d box (J (root z)))
    (trace : PureKeyTrace heads joint large small t first different align z key)
    (a b : Pauli.Route.SpinFrame D (Ω (root z)))
    (L Linv R Rinv B Bback : Matrix (Letter (D := D) t i) (Letter (D := D) t i) (Ω (root z)))
    (ll : L * Linv = 1) (ll' : Linv * L = 1)
    (rr : R * Rinv = 1) (rr' : Rinv * R = 1)
    (unitScalar : Ω (root z)) (unitLive : unitScalar ≠ 0)
    (weighted : trace.stamp.pair.submatrix id align = unitScalar • (L * B * R))
    (bookRight : B * Bback = 1) (bookLeft : Bback * B = 1)
    (C : Matrix (Letter (D := D) t i) (Letter (D := D) t i) ℂ)
    (bookAlong : Along (model (root z)).model.place C B)
    {P Q : Matrix (Fin box) (Fin box) ℂ}
    (s : SlotLift P (Letter (D := D) t i)) (u : SlotLift Q (Letter (D := D) t i))
    (sourceU : Along (model (root z)).model.place s.U
      (Along.SlotCoordinates.reframe
        ((trace.sourcePullback z key).pullBy L Linv ll ll') (Pauli.Route.numberedGauge e₀ a.2)).U)
    (sourceV : Along (model (root z)).model.place s.V
      (Along.SlotCoordinates.reframe
        ((trace.sourcePullback z key).pullBy L Linv ll ll') (Pauli.Route.numberedGauge e₀ a.2)).V)
    (targetU : Along (model (root z)).model.place u.U
      (Along.SlotCoordinates.reframe
        ((trace.targetPullback z key).pullBy Rinv R rr' rr) (Pauli.Route.numberedGauge e₀ b.2)).U)
    (targetV : Along (model (root z)).model.place u.V
      (Along.SlotCoordinates.reframe
        ((trace.targetPullback z key).pullBy Rinv R rr' rr) (Pauli.Route.numberedGauge e₀ b.2)).V)
    (physicalForward physicalBackward : Matrix (Fin box) (Fin box) ℂ)
    (pf : (Pauli.Route.numberedGauge e₀ a.1).U * physicalForward *
      (Pauli.Route.numberedGauge e₀ b.1).V = s.bridge u C C⁻¹)
    (pb : (Pauli.Route.numberedGauge e₀ b.1).U * physicalBackward *
      (Pauli.Route.numberedGauge e₀ a.1).V = u.bridge s C⁻¹ C) :=
  let U := (readPairColumn (D := Letter (D := D) t) i j different
    (nativeKet heads joint t z.val) trace.column).submatrix id align
  Pauli.Route.Comparison.read_weighted_column e₀ (model (root z)).model.place
    (θ (root z)).toRingHom a b s u (sourceSlot heads joint t first small z.val)
    ((targetSlot heads joint t first small z.val).retype align)
    (R := U) (R' := trace.back) (trace.gaugeInverse i) (trace.targetInverse z key)
    (U := L) (U' := Linv) (V := R) (V' := Rinv)
    («Z» := trace.stamp.pair.submatrix id align)
    ⟨ll,ll'⟩ ⟨rr',rr⟩ bookAlong ⟨bookRight,bookLeft⟩
    (trace.square_column_projective agree z key).2.2 unitScalar unitLive weighted
    sourceU sourceV targetU targetV physicalForward physicalBackward pf pb trace.keyFormula

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
