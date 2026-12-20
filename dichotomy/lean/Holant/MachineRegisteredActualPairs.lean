import Holant.MachineRegisteredActualKey
import Holant.MachineFibreMeasuredSteps
import Holant.MachineFibreActivePackets
import Holant.MachineFibreBookedCount
import Holant.ScalarCoverChoiceTiles

/-! Close every active panel with the same selected trace used by the angular trial. -/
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
local instance actualPairsGround (x : X) : Algebra (S x).K (J x) :=
  inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable {w : ℕ} (bound : Fintype.card D ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)

variable (book : ∀ x,NormalBook (model x).model) [∀ x,CharP (Ω x) (p x)]
  (square : ∀ x,(Fintype.card D)^2 < p x)

local notation "Q" => Data.TerminalAlphabet.Queries heads.P bound
local notation "A" => {q : Q // heads.choiceOccupied bound joint q}
local notation "base" => (fun q : A => Sigma.fst (Subtype.val q))

open Oracle.Chart.Weyl Oracle.Routing Oracle.Blocks Oracle.Transfer
open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

variable (panel : heads.PointPanel)
  (data : Data.InputData enc (terminalData T G ρ e i₀ z))
  (indexed : Extension.Indexed enc (Data.order (terminalData T G ρ e i₀ z)) l)
  (ops : l.RingOps false (fun _ => True) enc)
  {m : ℕ} (arity : ∀ x v,Fintype.card (((terminalData T G ρ e i₀ z) x).I v) ≤ m)
local notation "counts₀" => (heads.booked_pointCount_read joint book square data ops indexed arity)
local notation "packets₀" => (heads.activePackets bound joint book square panel data ops counts₀)
local notation "reads₀" => (heads.active_packets_read bound joint book square panel data ops counts₀)
local notation "tiles₀" => (heads.active_tiles bound joint book square packets₀ reads₀)
variable (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))

local notation "guide₁" => (heads.pointGuide (heads.visitCompressedLive joint) (heads.visitNumericalBond joint))
local notation "site₁" => (heads.choiceSite bound joint selected)

set_option maxHeartbeats 1800000 in
theorem actual_pairs (keys : heads.ActualKeys joint square selected) :
    letI : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
    ∀ limited : ∀ x,(site₁ x).Limited (guide₁ x) w,
      let route := heads.choicePanel bound joint width selected guide₁ limited
      ∀ q : A,Nonempty (Fibre.PanelPairs (route (base q)) q.val.2 (tiles₀ q)) := by
  let _ : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
  intro limited route q
  exact ⟨heads.measuredPairs bound joint book square selected keys.active packets₀ width limited q
    (tiles₀ q) (heads.measured_steps bound joint book square selected keys.active packets₀
      keys.traced reads₀ q)⟩

end Holant.Oracle.Modular.TerminalProjectors
