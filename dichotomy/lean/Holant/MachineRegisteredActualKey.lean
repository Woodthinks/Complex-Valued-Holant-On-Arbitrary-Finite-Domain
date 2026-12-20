import Holant.MachineFibreChosenTransfer
import Holant.ResidueTerminalTraceAt
import Holant.MachineRegisteredTrialPhase
import Holant.MachineFibrePointGuide
import Holant.ClassicalRouteFaithful

/-! A single chosen key is used by the numerical guide, the angular phase trial, and the measured local pairing. -/
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Oracle.Book UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)

variable (book : ∀ x,NormalBook (model x).model) [∀ x,CharP (Ω x) (p x)]

open Oracle.Transfer
open Channel.Filtration.Data

variable (square : ∀ x,(Fintype.card D)^2 < p x)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
local notation "visCode" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
local notation "guide₁" => (heads.pointGuide (heads.visitCompressedLive joint) (heads.visitNumericalBond joint))
local notation "active₁" => heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint)
local notation "read₁" => (Keys (fun q : active₁ => visCode q.val) (l.pull (fun q => q.val.origin)) selected)
local notation "line₁" => (∀ x,heads.TrialLineRead joint book selected x)
local notation "step₁" => (heads.SelectedPureSteps joint (heads.visitNumericalBond joint) selected)
local notation "trace₁" =>
  (letI : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
   letI : ∀ y,IsScalarTower (K y) (J y) (Ω y) := fun y =>
     IsScalarTower.of_algebraMap_eq (fun a => ((θ y).commutes a).symm)
   ∀ q,VisitBranch.PureTraceAt heads joint square q (selected q))

structure ActualKeys : Prop where
  readable : read₁
  active : step₁
  traced : trace₁

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem ActualKeys.steps (keys : heads.ActualKeys joint square selected) :
    ∀ q,(selected q).1 = visitSource q.val ∧ (selected q).2.1 = visitTarget q.val ∧
      Pauli.Route.StepAt
        (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
          q.val.origin q.val.start (visitSource q.val))
        (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
          q.val.origin q.val.finish (visitTarget q.val)) (selected q).2.2 := by
  intro q
  obtain ⟨source,target,M,raw⟩ := keys.active q
  exact ⟨source,target,M,True,raw⟩

end Holant.Oracle.Modular.TerminalProjectors
