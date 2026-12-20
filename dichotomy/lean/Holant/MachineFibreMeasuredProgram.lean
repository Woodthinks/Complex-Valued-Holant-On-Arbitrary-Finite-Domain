import Holant.MachineFibreChoiceProgram
import Holant.MachineFibreActivePackets
import Holant.MachineFibreBookedCount
import Holant.ScalarCoverChoiceTiles

/-! The booked projector panel supplies the entire selected fibre,
including its coefficients, labels and terminal comparisons. Once
the visits agree with the paired axes, generation yields the exact
sector contraction and the clear criterion on all choices. -/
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
local instance measuredProgramAlgebra (x : X) : Algebra (S x).K (J x) :=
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
  (guide : ∀ x,Guide (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)) (Fintype.card D))

variable (limited : ∀ x,(heads.choiceSite bound joint selected x).Limited (guide x) w)
  {H : X → Type} [∀ x,Field (H x)] [∀ x,Fintype (H x)] [∀ x,DecidableEq (H x)]
  [∀ x,Algebra (J x) (H x)] [∀ x,CharP (H x) (p x)]
  {f : Index H} {k : ℕ}

local notation "route₀" => (heads.choicePanel bound joint width selected guide limited)

abbrev measuredValid (q : A) :
    letI : Algebra (J (base q)) (Ω (base q)) := (θ (base q)).toRingHom.toAlgebra
    ((packets₀).filled coeff₀ q).Valid d (m*d) (Ω (base q)) := by
  let _ : ∀ x,Algebra (J x) (Ω x) := fun x => (θ x).toRingHom.toAlgebra
  exact Data.TerminalLineAlphabet.packetValid (Ω:=Ω) heads.P bound active₀ layout₀ packets₀ coeff₀ degree₀
    arity cert₀ tiles₀ q

local notation "valid₀" => (heads.measuredValid bound joint book square panel data indexed ops arity)

theorem measured_program :
    letI : ∀ x,Algebra (J x) (Ω x) := fun x => (θ x).toRingHom.toAlgebra
    ∀ (_adequate : Adequate d J Ω k) (_extension : Extension.Indexed enc l f)
    (_extDegree : ∀ x,k ∣ Module.finrank (J x) (H x))
    (large : ∀ x,d < p x) (ψ : ∀ x,H x →ₐ[J x] Ω x)
    (_pairs : ∀ q : A,Nonempty (Fibre.PanelPairs (route₀ (base q)) q.val.2 (tiles₀ q))),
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
  intro adequate extension extDegree large ψ pairs
  exact heads.choicePanel_program bound joint width selected guide limited layout₀ packets₀ ord₀ coeff₀
    degree₀ arity cert₀ tiles₀ data indexed counts₀
    (heads.active_layout_reads bound joint book square data indexed ops arity)
    (heads.active_coefficients_read bound joint book square packets₀ data indexed ops arity)
    adequate extension extDegree large ψ pairs (heads.active_filled_value bound joint book square packets₀)

end Holant.Oracle.Modular.TerminalProjectors
