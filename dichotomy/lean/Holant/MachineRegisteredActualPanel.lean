import Holant.MachineFibreLineComplete
import Holant.MachineFibreSeedLabelTests
import Holant.ScalarCoverPanelComplete
import Holant.MachineFibreBookedCount
import Holant.ResidueTerminalVisitLive
import Holant.ResidueTerminalVisitNumericalBond

/-! The seed test supplies initial labels. Propagation covers exactly the marked positions, and unmarked coordinates receive their canonical sector projectors. -/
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
local instance actualPanelGround (x : X) : Algebra (S x).K (J x) :=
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
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
local notation "visCode" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

local notation "active₁" => heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint)
local notation "read₁" => (Keys (fun q : active₁ => visCode q.val) (l.pull (fun q => q.val.origin)) selected)
local notation "line₁" => (∀ x,heads.TrialLineRead joint book selected x)

include data indexed arity square in
omit [(x : X) → DecidableEq (J x)] in
theorem actual_panel
    (selectedRead : read₁) (lineRead : line₁)
    (recognition : heads.SeedRecognition joint large)
    (copies : heads.SeedLabelsExist joint) :
    Nonempty heads.PointPanel := by
  have alive := heads.visit_compressed_live_read joint data indexed arity
  have bond := heads.visit_numerical_bond_read joint data indexed.field indexed arity
  have tests : heads.SeedLabelTests joint := heads.seed_label_tests joint large recognition data indexed arity alive bond
  refine (heads.marked_panel_of_seed_tests joint book selected square
    data indexed.field arity alive bond selectedRead tests copies lineRead).elim fun panel => ?_
  have marked := heads.booked_pointMarked_read joint book square data indexed.field indexed arity
  exact ⟨heads.completePanel panel indexed.field marked large⟩

end Holant.Oracle.Modular.TerminalProjectors
