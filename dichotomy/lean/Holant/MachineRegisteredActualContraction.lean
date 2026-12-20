import Holant.MachineRegisteredActualCore
import Holant.MachineRegisteredActualSelection
import Holant.MachineRegisteredActualPhase

/-! Combine angular pure rows and the seed recognizer into the weighted terminal contraction. -/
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
local instance actualContractionGround (x : X) : Algebra (S x).K (J x) :=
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


include book data indexed in
set_option maxHeartbeats 1400000 in
theorem actual_contraction
    (orbit : ∀ x,(model x).BookOrbit) (live : ∀ x,(S x).live)
    {large : ∀ x,d < p x} (recognition : heads.SeedRecognition joint large)
    (copies : heads.SeedLabelsExist joint) :
    Nonempty (WeightedTerminalContraction heads p joint.sectors) := by
  have arity : ∀ x v,Fintype.card ((S x).I v) ≤ b := actual_arity (model := model)
  have square : ∀ x,d ^ 2 < p x := actual_square (model := model)
  exact (heads.actual_selection joint book data indexed arity square).elim fun selected keys =>
    (heads.actual_phase joint book square selected keys).elim fun t tested =>
      heads.actual_from_phase joint book data indexed square selected orbit live recognition copies
        keys t tested.1 tested.2

end Holant.Oracle.Modular.TerminalProjectors
