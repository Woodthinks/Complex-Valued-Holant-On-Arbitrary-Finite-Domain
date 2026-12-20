import Holant.ScalarCoverVertexActive
import Holant.ScalarCoverProbeChecks
import Holant.MachineRegisteredMeasuredLines
import Holant.MachineRegisteredTrialProgram

/-! Assemble the measured block table with its common sector
catalogue, line tests and prefix trials in one set of coordinates. -/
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
local instance measuredProgramGround (x : X) : Algebra (S x).K (J x) :=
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
local notation "layout₀" => (heads.activeLayout bound joint book square)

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
local notation "ord₀" => (heads.active_packets_ordered bound joint book square panel data ops counts₀)
local notation "reads₀" => (heads.active_packets_read bound joint book square panel data ops counts₀)
local notation "tiles₀" => (heads.active_tiles bound joint book square packets₀ reads₀)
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

local notation "pos₀" => (heads.chosen_pointCount_positive bound)
local notation "small₀" => heads.pointCount_bound
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable (pop : ∀ x c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)

local notation "visCode" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
local notation "regroup₀" => Oracle.Chart.Transfer.numberedRegroup (Pauli.Sites.Selection.matrixAlphabet D)
local notation "site₀" => (heads.choiceSite bound joint selected)

set_option maxHeartbeats 2800000 in
theorem measured_contraction
    (codes : ∀ x,heads.DirectCodes x)
    (orbit : ∀ x,(model x).BookOrbit)
    (tests : ∀ x,heads.TrialCatalog x (pop x) (panel.line x) (codes x) bound width
      (site₀ x) (guide x) (regroup₀) (limited x))
    (selectedRead : Keys (fun q : heads.VisitPure (heads.visitCompressedLive joint)
      (heads.visitNumericalBond joint) => visCode q.val) (l.pull (fun q => q.val.origin)) selected)
    (guided : Guided enc guide) (small : ∀ x,w < p x)
    (adequate :
      letI : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
      Adequate d J Ω k) (extension : Extension.Indexed enc l f)
    (extDegree : ∀ x,k ∣ Module.finrank (J x) (H x))
    (large : ∀ x,d < p x) (ψ : ∀ x,letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra; H x →ₐ[J x] Ω x)
    (pairs :
      letI : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
      ∀ q : A,Nonempty (Fibre.PanelPairs (route₀ (base q)) q.val.2 (tiles₀ q))) :
    Nonempty (WeightedTerminalContraction heads p joint.sectors) := by
  let _ : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
  have prepared := heads.choicePanel_presented bound joint width selected guide limited
    data ops indexed arity counts₀ selectedRead guided
  refine (heads.measured_program bound joint book square panel data indexed ops arity
    width selected guide limited adequate extension extDegree large ψ pairs).elim fun chart witness =>
    witness.2.elim fun names h => ?_
  let labels := Data.TerminalLineAlphabet.packetNaming (l := d^2)
    heads.P heads.pointCount bound width pos₀ small₀ query₀ layout₀ packets₀ ord₀ chart names
  let B := liveFrame route₀ active₀ chart labels
  have line := heads.measured_lines bound joint book square panel data indexed ops arity
    width selected guide limited pop large ψ chart names
     (heads.active_vertex_lifts bound joint book square panel data ops counts₀ width pop ψ chart names)
  refine heads.registered_program p joint.sectors bound width site₀ guide (regroup₀) limited
    pop panel.line codes (heads.bookInput book) extension B prepared h.1
    (fun x => (heads.bookInput_flat book x).available) data ops arity counts₀
    (heads.probeSite_read panel bound width data ops counts₀ book pop large codes indexed) orbit ?_
    tests ψ line small h.2.1 h.2.2
  intro x
  exact heads.routeSite_depends bound (fun y s t a => heads.visitCompiled
    (heads.visitCompressedLive joint) (heads.visitNumericalBond joint) selected ⟨y,s,t,a⟩) x

end Holant.Oracle.Modular.TerminalProjectors
