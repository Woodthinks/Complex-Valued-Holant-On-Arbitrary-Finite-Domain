import Holant.MachineRegisteredActualKey
import Holant.ResiduePhaseRows
import Holant.ResiduePhaseExistence

/-! Angular phases and the unshifted row share one selection of pure steps. -/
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
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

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
local notation "t₁" => (∀ x w,Channel.Filtration.Local.Directions ((model x).model.scan.r.localDirections w))

theorem actual_phase (keys : heads.ActualKeys joint square selected) :
    ∃ t : t₁,(∀ x,heads.TrialMeasured joint selected x (heads.phaseTrial joint book x square (t x))) ∧
      (∀ x,heads.TrialLineRead joint book selected x) := by
  let _ : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
  let _ : ∀ y,IsScalarTower (K y) (J y) (Ω y) := fun y =>
    IsScalarTower.of_algebraMap_eq (fun a => ((θ y).commutes a).symm)
  have agree : ∀ y,(algebraMap (J y) (Ω y)) = (θ y).toRingHom := fun _ => rfl
  choose u angular using fun x => (model x).model.angular_exists
  exact ⟨fun x => (model x).model.phase + u x,
    VisitBranch.trial_measured_of_trace heads joint agree book square selected keys.traced u angular,
    VisitBranch.line_read_of_trace heads joint agree book square selected keys.traced⟩

end Holant.Oracle.Modular.TerminalProjectors
