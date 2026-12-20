import Holant.ResiduePhaseInvoke
import Holant.ResiduePhaseCompare
import Holant.MachineRegisteredTrialMeasured

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
attribute [local instance] VisitBranch.letterNonempty
open Oracle.Transfer UniformNormalMenus

variable [∀ x,Algebra (J x) (Ω x)] [∀ x,IsScalarTower (K x) (J x) (Ω x)]
  (agree : ∀ x,(algebraMap (J x) (Ω x)) = (θ x).toRingHom)
  (book : ∀ x,NormalBook (model x).model)
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)

local notation "box" => Fintype.card (D × D)
local notation "sel" => (fun x => (model x).model.scan.Selection)

include agree in
omit [(x : X) → Fintype (J x)] [∀ (x : X), IsScalarTower (K x) (J x) (Ω x)] in
theorem trial_measured_of_trace
    (rowKeys : ∀ q : heads.VisitPure (heads.visitCompressedLive joint)
    (heads.visitNumericalBond joint),Key d box (J q.val.origin))
    (traced : ∀ q,PureTraceAt heads joint large q (rowKeys q))
    (u : ∀ x w,Channel.Filtration.Local.Directions ((model x).model.scan.r.localDirections w))
    (angular : ∀ x,(model x).model.Angular (u x)) (x : X) :
    heads.TrialMeasured joint rowKeys x (heads.phaseTrial joint book x large
      ((model x).model.phase + u x)) := by
  let P := fun x key v a r s => MeasuredRow (model := model) (θ := θ) x key v a r s
    ((model x).model.phase + u x)
  apply heads.phase_measured joint book rowKeys x large
  intro v i j _ a q h
  refine RowFor.deliver heads P x v a i j (rowKeys ⟨q,h⟩) ?_
  exact PureTraceAt.invoke heads joint large P
    (fun _ _ _ _ z key _ tr => tr.measured_angular agree z key (angular _))
    rowKeys traced ⟨q,h⟩

include agree in
omit [(x : X) → Fintype (J x)] [∀ (x : X), IsScalarTower (K x) (J x) (Ω x)] in
theorem line_read_of_trace
    (rowKeys : ∀ q : heads.VisitPure (heads.visitCompressedLive joint)
    (heads.visitNumericalBond joint),Key d box (J q.val.origin))
    (traced : ∀ q,PureTraceAt heads joint large q (rowKeys q))
    (x : X) : heads.TrialLineRead joint book rowKeys x := by
  let P := fun (x : X) (key : Key d box (J x)) (v : Fin (G x).vertices)
      (a : (sel x).LabelsAt v) (i j : (sel x).Positions v) =>
    (sel x).hit (heads.bookInput book x) ((sel x).point v a i) →
      MeasuredRow (model := model) (θ := θ) x key v a i j (book x).original
  apply heads.book_line_read joint book rowKeys x large
  intro v i j _ a hit q h
  refine RowFor.deliver heads P x v a i j (rowKeys ⟨q,h⟩) ?_ hit
  exact PureTraceAt.invoke heads joint large P
    (fun _ _ _ _ z key _ tr => tr.measured_book agree book z key)
    rowKeys traced ⟨q,h⟩

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
