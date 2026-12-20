import Holant.MachineFibreMeasuredProgram
import Holant.MachineRegisteredActiveLines

/-! The packet lift at each occupied site supplies the line-value
and support clauses used by the weighted contraction. At a vacant
choice both the book value and a local site test vanish. -/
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
local instance measuredLinesGround (x : X) : Algebra (S x).K (J x) :=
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
local notation "coeff₀" => (heads.activeCoefficients bound joint book square packets₀)
local notation "query₀" => (Subtype.val : A → Q)
local notation "active₀" => (heads.choiceOccupied bound joint)
variable (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (guide : ∀ x,Guide (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)) (Fintype.card D))

variable (limited : ∀ x,(heads.choiceSite bound joint selected x).Limited (guide x) w)
  {H : X → Type} [∀ x,Field (H x)] [∀ x,DecidableEq (H x)]
  [∀ x,Algebra (J x) (H x)] [∀ x,CharP (H x) (p x)]
  {f : Index H} {k : ℕ}

local notation "route₀" => (heads.choicePanel bound joint width selected guide limited)

local notation "valid₀" => (heads.measuredValid bound joint book square panel data indexed ops arity)
local notation "pos₀" => (heads.chosen_pointCount_positive bound)
local notation "small₀" => heads.pointCount_bound
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable (pop : ∀ x c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)

theorem measured_lines :
    letI : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
    ∀ (large : ∀ x,d < p x) (ψ : ∀ x,H x →ₐ[J x] Ω x)
    (chart : ∀ q : A,Fibre.Placed (valid₀ q) (ψ (base q)) (large (base q)))
    (names : ∀ q,(chart q).PacketNames)
    (_lifts : ∀ (q : A) (u : heads.PointLines (base q)),heads.pointAligned (base q) bound q.val.2 u →
      let x := base q
      let ur := heads.permuteRow x (pop x) (panel.line x) u
      let s := Data.TerminalLineAlphabet.packetIndex heads.P heads.pointCount bound width
        pos₀ query₀ layout₀ packets₀ ord₀ chart q u
      (chart q).ScaledVertexLifts (ψ x).toRingHom (model x).model.place s
        (fun v => heads.pointExpectation x (pop x) (heads.bookInput book x) q.val.2 ur
          ((S x).nodes.order.symm v))
        (fun v => heads.pointSiteTest x (pop x) bound (heads.bookInput book x) q.val.2 ur
          ((S x).nodes.order.symm v))),
    let labels := Data.TerminalLineAlphabet.packetNaming (l := d^2)
      heads.P heads.pointCount bound width pos₀ small₀ query₀ layout₀ packets₀ ord₀ chart names
    let B := liveFrame route₀ active₀ chart labels
    ∀ x q u,heads.EvaluatesLine x (pop x) (panel.line x) bound (heads.bookInput book x) q u
      ((ψ x).toRingHom (ClassicalSum.Block.lines (B x q) u)) := by
  let _ : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
  intro large ψ chart names lifts labels B x q u
  by_cases occupied : heads.choiceOccupied bound joint ⟨x,q⟩
  · let i : A := ⟨⟨x,q⟩,occupied⟩
    have h := heads.active_evaluates_line bound joint book square width packets₀ ord₀
      (m := m*d) (coeff := coeff₀) (valid := valid₀) (large := large) ψ chart names
      i (pop x) (panel.line x) u (lifts i u)
    have value := liveFrame_lines route₀ active₀ chart labels i u
    exact (congrArg (fun t => heads.EvaluatesLine x (pop x) (panel.line x) bound
      (heads.bookInput book x) q u ((ψ x).toRingHom t)) value).mpr h
  · have blank : B x q = none := liveFrame_blank route₀ active₀ chart labels x q occupied
    have value : (ψ x).toRingHom (ClassicalSum.Block.lines (B x q) u) = 0 := by
      rw [blank]
      exact map_zero _
    rw [value]
    exact heads.inactive_evaluates_line bound joint book x (pop x) (panel.line x) q u occupied (square x)

end Holant.Oracle.Modular.TerminalProjectors
