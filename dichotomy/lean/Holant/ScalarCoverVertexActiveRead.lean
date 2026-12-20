import Holant.MachineRegisteredActiveOrder
import Holant.ScalarCoverVertexName
import Holant.ScalarCoverVertexMeasured
import Holant.ScalarCoverChoiceCoefficients

/-! An aligned numerical line in an occupied choice meets the
registered measurement predicate on the original wire. -/
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Oracle.Book UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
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
local notation "base" => (fun q : A => Sigma.fst (Subtype.val q))
local notation "pick" => (fun q : A => Data.TerminalAlphabet.chosen heads.P bound (Subtype.val q))
local notation "actual₀" => (fun q : A => Data.TerminalAlphabet.chosen_live heads.P bound (Subtype.val q))
local notation "layout₀" => (heads.activeLayout bound joint book square)

variable (panel : heads.PointPanel)
  (data : Data.InputData enc (terminalData T G ρ e i₀ z))
  (ops : l.RingOps false (fun _ => True) enc)
  (countRead : ∀ {Z : Type} {src : Z → Oracle.Word} (t : Z → X)
    (pos : ∀ u,((terminalData T G ρ e i₀ z) (t u)).C × Fin (Fintype.card D)),
    Computes src (fun u => enc (t u)) → Read src (fun u => Data.TerminalLineAlphabet.registerBook
      («S» := terminalData T G ρ e i₀ z) (a := Fintype.card D) (t u)) pos →
    ∀ i,Counts src (fun u => heads.pointCount (t u) (pos u).1 (pos u).2 i))

open Data.TerminalLineAlphabet Quadratic.Mixed.WeylNetwork
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq
local notation "pos₀" => (heads.chosen_pointCount_positive bound)
local notation "query₀" => (Subtype.val : A → Q)
local notation "packets₀" => (heads.activePackets bound joint book square panel data ops countRead)
local notation "ord₀" => (heads.active_packets_ordered bound joint book square panel data ops countRead)
variable (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  {L : X → Type} [∀ x,Field (L x)] [∀ x,Algebra (J x) (L x)]
  [∀ x,CharP (L x) (p x)] {m : ℕ}

local notation "coeff₀" => (heads.activeCoefficients bound joint book square packets₀)
variable (pop : ∀ x c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)

theorem active_measured_letter :
    letI : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
    ∀ {valid : ∀ q : A,((packets₀).filled coeff₀ q).Valid d m (Ω (base q))}
    {large : ∀ x,d < p x} (ψ : ∀ x,L x →ₐ[J x] Ω x)
    (chart : ∀ q : A,Fibre.Placed (valid q) (ψ (base q)) (large (base q)))
    (q : A) (u : heads.PointLines (base q)) (_aligned : heads.pointAligned (base q) bound q.val.2 u)
    (i : Fin (chart q).A.n),
    let x := base q
    let ur := heads.permuteRow x (pop x) (panel.line x) u
    let s := packetIndex heads.P heads.pointCount bound width pos₀ query₀ layout₀ packets₀ ord₀ chart q u
    heads.MeasuredAt joint x (pop x) ur (pick q) (actual₀ q) ((layout₀ q).registeredPlace i)
      (((chart q).A.Q i (s i)).map (ψ x).toRingHom) := by
  let _ : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
  refine fun {_valid} {_large} ψ chart q u aligned i => ?_
  intro x ur s
  let k := (layout₀ q).registeredPlace i
  exact ⟨heads.probeAt panel bound x q.val.2 u k,
    heads.probeAt_holds panel bound x (pop x) q.val.2 u k (aligned k),
    finCongr (heads.active_width bound joint book square q i),fun _ => rfl,
    heads.active_packet_order bound joint book square panel data ops countRead width ψ chart q u i⟩

end Holant.Oracle.Modular.TerminalProjectors
