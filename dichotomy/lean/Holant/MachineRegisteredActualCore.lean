import Holant.MachineRegisteredTrialContraction
import Holant.MachineRegisteredActualGuide
import Holant.MachineRegisteredActualBounds
import Holant.MachineRegisteredActualExtension
import Holant.MachineRegisteredActualPairs
import Holant.MachineRegisteredActualPanel

/-! Terminal assembly with the measured rows as explicit hypotheses. No choice of field degree, width, catalogue or panel is left to the caller. -/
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
local instance actualCoreGround (x : X) : Algebra (S x).K (J x) :=
  inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)

variable (book : ∀ x,NormalBook (model x).model) [∀ x,CharP (Ω x) (p x)]

open Oracle.Chart.Weyl Oracle.Routing Oracle.Blocks Oracle.Transfer
open Channel.Filtration.Data

variable [∀ x,Fact (p x).Prime] [∀ x,IsAlgClosed (Ω x)]
  (data : Data.InputData enc (terminalData T G ρ e i₀ z))
  (indexed : Extension.Indexed enc (Data.order (terminalData T G ρ e i₀ z)) l)

variable (square : ∀ x,(Fintype.card D)^2 < p x)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
local notation "t₁" => (∀ x w,Channel.Filtration.Local.Directions ((model x).model.scan.r.localDirections w))

include data indexed in
set_option maxHeartbeats 2800000 in
theorem actual_from_phase
    (orbit : ∀ x,(model x).BookOrbit) (live : ∀ x,(S x).live)
    {large : ∀ x,d < p x} (recognition : heads.SeedRecognition joint large)
    (copies : heads.SeedLabelsExist joint)
    (keys : heads.ActualKeys joint square selected)
    (t : t₁) (measured : (∀ x,heads.TrialMeasured joint selected x (heads.phaseTrial joint book x square (t x))))
    (lineRead : ∀ x,heads.TrialLineRead joint book selected x) :
    Nonempty (WeightedTerminalContraction heads p joint.sectors) := by
  have arity : ∀ x v,Fintype.card ((S x).I v) ≤ b := actual_arity (model := model)
  have guided := heads.actual_guided joint data indexed arity
  refine (heads.actual_panel joint book data indexed arity large square selected
    keys.readable lineRead recognition copies).elim fun panel => ?_
  have pop := fun x c => heads.alphabet_positive live ⟨x,c⟩
  let guide := heads.pointGuide (heads.visitCompressedLive joint) (heads.visitNumericalBond joint)
  have widths := actual_width (D := D)
  have bound := widths.1
  have width := widths.2.1
  have capacity := widths.2.2
  have small : ∀ x,d ^ 10 < p x := fun x =>
    EvaluationModel.route_large (model := model) (p x) x
  let _ : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
  apply with_register_extension (Ω := Ω) p d indexed.field
  intro H field finite equality algebra char idx degree sufficient ext cover ψ
  exact heads.contraction_of_trials bound joint book square panel data indexed indexed.field arity
    width selected guide pop (fun x => heads.phaseTrial joint book x square (t x))
    (ActualKeys.steps heads joint square selected keys) measured capacity orbit keys.readable
    guided small sufficient ext cover large ψ
    (heads.actual_pairs bound joint book square panel data indexed indexed.field arity width selected keys)

end Holant.Oracle.Modular.TerminalProjectors
