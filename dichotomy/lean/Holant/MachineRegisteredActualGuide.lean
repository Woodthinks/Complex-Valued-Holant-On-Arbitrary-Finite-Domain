import Holant.MachineFibrePointGuide
import Holant.ResidueTerminalVisitLive
import Holant.ResidueTerminalVisitNumericalBond
import Holant.ScalarBookedData

/-! The visit flags determine the guide for both marked positions and pure cycles. -/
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
local instance actualGuideGround (x : X) : Algebra (S x).K (J x) :=
  inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)

variable (book : ∀ x,NormalBook (model x).model) [∀ x,CharP (Ω x) (p x)]

open Oracle.Transfer
open Channel.Filtration.Data

variable (data : Data.InputData enc (terminalData T G ρ e i₀ z))
  (indexed : Extension.Indexed enc (Data.order (terminalData T G ρ e i₀ z)) l)
  {m : ℕ} (arity : ∀ x v,Fintype.card (((terminalData T G ρ e i₀ z) x).I v) ≤ m)
  (large : ∀ x,Fintype.card D < p x)
  (square : ∀ x,(Fintype.card D)^2 < p x)

include data indexed arity in
omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem actual_guided :
    Guided enc (heads.pointGuide (heads.visitCompressedLive joint) (heads.visitNumericalBond joint)) :=
  heads.point_guided (heads.visitCompressedLive joint) (heads.visitNumericalBond joint)
    data indexed.field arity (heads.visit_compressed_live_read joint data indexed arity)
    (heads.visit_numerical_bond_read joint data indexed.field indexed arity)

end Holant.Oracle.Modular.TerminalProjectors
