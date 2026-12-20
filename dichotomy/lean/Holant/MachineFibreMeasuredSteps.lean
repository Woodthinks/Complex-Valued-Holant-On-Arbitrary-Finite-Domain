import Holant.MachineFibreMeasuredArc
import Holant.MachineFibreMeasuredReturns

/-! Combine the two orientations with the trace condition for registered cycles at a single occupied selection. -/
set_option autoImplicit false
set_option quotPrecheck false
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

variable {w : ℕ} (bound : Fintype.card D ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)

variable (book : ∀ x,NormalBook (model x).model) [∀ x,CharP (Ω x) (p x)]
  (square : ∀ x,(Fintype.card D)^2 < p x)

local notation "Q" => Data.TerminalAlphabet.Queries heads.P bound
local notation "A" => {q : Q // heads.choiceOccupied bound joint q}
local notation "code" => (fun q : A => Data.TerminalAlphabet.choiceCode (enc := enc) heads.P bound (Subtype.val q))
local notation "base" => (fun q : A => Sigma.fst (Subtype.val q))
local notation "pick" => (fun q : A => Data.TerminalAlphabet.chosen heads.P bound (Subtype.val q))
local notation "actual₀" => (fun q : A => Data.TerminalAlphabet.chosen_live heads.P bound (Subtype.val q))
local notation "joint₀" => (heads.activeJoint bound joint)
local notation "layout₀" => (heads.activeLayout bound joint book square)

open Oracle.Transfer
local notation "live₀" => (heads.visitCompressedLive joint)
local notation "bond₀" => (heads.visitNumericalBond joint)
local notation "guide₀" => (heads.pointGuide live₀ bond₀)
local notation "input₀" => (heads.bookInput book)
local notation "ends₀" => (fun q : A => Data.FormalEnd (S (base q)) d)
local notation "req₀" => (fun q : A => heads.chosenVisit (base q) (pick q))
local notation "edge₀" => (fun q : A => heads.choiceEdge (base q) (pick q) (input₀ (base q)))
local notation "hit₀" => (fun q : A => heads.choiceHit (base q) (pick q) (input₀ (base q)))

open Channel.Filtration.Physical Oracle.Chart.Transfer
variable (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (step : heads.SelectedPureSteps joint (heads.visitNumericalBond joint) selected)
local notation "site₀" => (heads.choiceSite bound joint selected)
local notation "visits₀" => (heads.bookedVisits bound joint book square selected step)
variable (packet : Data.PhysicalLayout.HeadPacketReads
    («S»:=fun q : {q : Data.TerminalAlphabet.Queries heads.P bound // heads.choiceOccupied bound joint q} =>
      (terminalData T G ρ e i₀ z) q.val.1)
    (fun q => Data.TerminalAlphabet.choiceCode (enc:=enc) heads.P bound q.val)
    (l.pull (fun q => q.val.1)) (heads.activeLayout bound joint book square) (Fintype.card D))

open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

local notation "coeff₀" => (heads.activeCoefficients bound joint book square packet)
local notation "filled₀" => (packet.filled (coeff₀))
open Oracle.Routing Oracle.Blocks
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq
local notation "num" => Pauli.Sites.Selection.matrixAlphabet D
local notation "map₀" => (fun q : A => (θ (base q)).toRingHom)
local notation "letters₀" => (heads.bookedLetters bound joint book square)
local notation "embed₀" => (fun q : A => (layout₀ q).pureEmbedding)
local notation "number₀" => (heads.bookedNumber bound joint book square)
local notation "lift₀" => (heads.bookedSlot bound joint book square selected step)
local notation "perm₀" => (numberedRegroup (Pauli.Sites.Selection.matrixAlphabet D))

local notation "reads₀" => (∀ q : A,∀ i,
    let k := ((layout₀) q).registeredPlace i
    heads.pointRead joint ⟨base q,k.1⟩ k.2 ⟨pick q k.1, actual₀ q k.1⟩ (packet.line q i))


omit [∀ x,DecidableEq (J x)] in
theorem measured_steps
    (traced :
      letI : ∀ x,Algebra (J x) (Ω x) := fun x => (θ x).toRingHom.toAlgebra
      letI : ∀ x,IsScalarTower (K x) (J x) (Ω x) := fun x =>
        IsScalarTower.of_algebraMap_eq (fun a => ((θ x).commutes a).symm)
      ∀ u,VisitBranch.PureTraceAt heads joint square u (selected u))
    (reads : reads₀) (q : A) :
    heads.MeasuredSteps bound joint book square selected step packet q
      (heads.active_tiles bound joint book square packet reads q) := by
  let _ : Algebra (J (base q)) (Ω (base q)) := (θ (base q)).toRingHom.toAlgebra
  let tiles := heads.active_tiles bound joint book square packet reads q
  exact ⟨heads.measured_registered bound joint book square selected step packet traced reads q,
    fun i => heads.measured_arc bound joint book square selected step packet traced q i false (tiles i.1),
    fun i => heads.measured_arc bound joint book square selected step packet traced q i true (tiles i.1)⟩

end Holant.Oracle.Modular.TerminalProjectors
