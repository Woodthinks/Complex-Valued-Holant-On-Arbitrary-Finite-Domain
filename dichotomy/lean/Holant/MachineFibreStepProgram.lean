import Holant.MachineFibreMeasuredProgram
import Holant.MachineFibreMeasuredSteps

/-! The numerical active program is determined by the actual selected visits.
No auxiliary panel, pair chart, or return predicate is supplied by the caller. -/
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
local instance stepProgramAlgebra (x : X) : Algebra (S x).K (J x) :=
  inferInstanceAs (Algebra (K x) (J x))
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

open Oracle.Chart.Weyl Oracle.Routing Oracle.Blocks ClassicalSum Oracle.Transfer
open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable (panel : heads.PointPanel)
  (data : Data.InputData enc (terminalData T G ρ e i₀ z))
  (indexed : Extension.Indexed enc (Data.order (terminalData T G ρ e i₀ z)) l)
  (ops : l.RingOps false (fun _ => True) enc)
  {m : ℕ} (arity : ∀ x v,Fintype.card (((terminalData T G ρ e i₀ z) x).I v) ≤ m)
local notation "counts₀" => (heads.booked_pointCount_read joint book square data ops indexed arity)
local notation "packets₀" => (heads.activePackets bound joint book square panel data ops counts₀)
local notation "ord₀" => (heads.active_packets_ordered bound joint book square panel data ops counts₀)
local notation "reads₀" => (heads.active_packets_read bound joint book square panel data ops counts₀)
local notation "coeff₀" => (heads.activeCoefficients bound joint book square packets₀)
local notation "tiles₀" => (heads.active_tiles bound joint book square packets₀ reads₀)
local notation "cert₀" => (heads.active_certificates bound joint book square packets₀ reads₀)
local notation "degree₀" => (heads.active_degree bound joint book square)
local notation "query₀" => (Subtype.val : A → Q)
local notation "active₀" => (heads.choiceOccupied bound joint)
variable (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))

local notation "guide₀" => (heads.pointGuide (heads.visitCompressedLive joint) (heads.visitNumericalBond joint))

variable (limited : ∀ x,(heads.choiceSite bound joint selected x).Limited
    (heads.pointGuide (heads.visitCompressedLive joint) (heads.visitNumericalBond joint) x) w)
  {H : X → Type} [∀ x,Field (H x)] [∀ x,Fintype (H x)] [∀ x,DecidableEq (H x)]
  [∀ x,Algebra (J x) (H x)] [∀ x,CharP (H x) (p x)]
  {f : Index H} {k : ℕ}

local notation "route₀" => (heads.choicePanel bound joint width selected guide₀ limited)

local notation "valid₀" => (heads.measuredValid bound joint book square panel data indexed ops arity)

theorem measured_program_of_steps
    (step : heads.SelectedPureSteps joint (heads.visitNumericalBond joint) selected)
    (traced :
      letI : ∀ x,Algebra (J x) (Ω x) := fun x => (θ x).toRingHom.toAlgebra
      letI : ∀ x,IsScalarTower (K x) (J x) (Ω x) := fun x =>
        IsScalarTower.of_algebraMap_eq (fun a => ((θ x).commutes a).symm)
      ∀ u,VisitBranch.PureTraceAt heads joint square u (selected u)) :
    letI : ∀ x,Algebra (J x) (Ω x) := fun x => (θ x).toRingHom.toAlgebra
    ∀ (_adequate : Adequate d J Ω k) (_extension : Extension.Indexed enc l f)
    (_extDegree : ∀ x,k ∣ Module.finrank (J x) (H x))
    (large : ∀ x,d < p x) (ψ : ∀ x,H x →ₐ[J x] Ω x),
    ∃ chart : ∀ q : A,Fibre.Placed (valid₀ q) (ψ (base q)) (large (base q)),
      Fibre.Generated code (f.pull base) chart ∧
      ∃ names : ∀ q,(chart q).PacketNames,
        let labels := Data.TerminalLineAlphabet.packetNaming (l := d^2)
          heads.P heads.pointCount bound width (heads.chosen_pointCount_positive bound)
          heads.pointCount_bound query₀ layout₀ packets₀ ord₀ chart names
        let B := liveFrame route₀ active₀ chart labels
        Oracle.Blocks enc (fun x => (route₀ x).U) (fun x => (route₀ x).V) f B ∧
        (∀ x c,(∑ u,Block.lines (B x c) u) ≠ 0 →
          (Block.clear (B x c) ↔ ∀ t,((route₀ x).batch.trial t).accepts c)) ∧
        ∀ x c,Block.contraction (B x c) =
          algebraMap (J x) (H x) (heads.choiceValue bound joint ⟨x,c⟩) := by
  let _ : ∀ x,Algebra (J x) (Ω x) := fun x => (θ x).toRingHom.toAlgebra
  intro adequate extension extDegree large ψ
  apply heads.measured_program bound joint book square panel data indexed ops arity width selected
    guide₀ limited adequate extension extDegree large ψ
  intro q
  exact ⟨heads.measuredPairs bound joint book square selected step packets₀ width limited q
    (tiles₀ q) (heads.measured_steps bound joint book square selected step packets₀ traced reads₀ q)⟩

end Holant.Oracle.Modular.TerminalProjectors
