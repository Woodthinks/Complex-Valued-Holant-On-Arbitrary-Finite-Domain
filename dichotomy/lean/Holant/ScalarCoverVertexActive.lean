import Holant.ScalarCoverVertexActiveRead
import Holant.ScalarCoverVertexDelivery
import Holant.ScalarCoverChoiceSupport

/-! The registered contribution, support predicate, and paired
scales are recovered in the active fibre's actual coordinates. -/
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
local notation "code" => (fun q : A => Data.TerminalAlphabet.choiceCode (enc := enc) heads.P bound (Subtype.val q))
local notation "base" => (fun q : A => Sigma.fst (Subtype.val q))
local notation "pick" => (fun q : A => Data.TerminalAlphabet.chosen heads.P bound (Subtype.val q))
local notation "actual₀" => (fun q : A => Data.TerminalAlphabet.chosen_live heads.P bound (Subtype.val q))
local notation "joint₀" => (heads.activeJoint bound joint)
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
local notation "reads₀" => (heads.active_packets_read bound joint book square panel data ops countRead)
variable (pop : ∀ x c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)

local notation "proj₀" => (heads.activeProjectors bound joint)
local notation "books₀" => (fun q : A => book (base q))
local notation "large₀" => (fun q : A =>
  (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (square (base q)))
local notation "occupied₀" => (heads.active_occupied bound joint book square)
local notation "square₀" => (fun q : A => square (base q))
local notation "sector₀" => (heads.activeSector bound joint book square)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1500000 in
theorem active_vertex_lifts :
    letI : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
    ∀ {valid : ∀ q : A,((packets₀).filled coeff₀ q).Valid d m (Ω (base q))}
    {large : ∀ x,d < p x} (ψ : ∀ x,L x →ₐ[J x] Ω x)
    (chart : ∀ q : A,Fibre.Placed (valid q) (ψ (base q)) (large (base q)))
    (_names : ∀ q,(chart q).PacketNames) (q : A) (u : heads.PointLines (base q))
    (_aligned : heads.pointAligned (base q) bound q.val.2 u),
    let x := base q
    let ur := heads.permuteRow x (pop x) (panel.line x) u
    let s := packetIndex heads.P heads.pointCount bound width pos₀ query₀ layout₀ packets₀ ord₀ chart q u
    (chart q).ScaledVertexLifts (ψ x).toRingHom (model x).model.place s
      (fun v => heads.pointExpectation x (pop x) (heads.bookInput book x) q.val.2 ur
        ((S x).nodes.order.symm v))
      (fun v => heads.pointSiteTest x (pop x) bound (heads.bookInput book x) q.val.2 ur
        ((S x).nodes.order.symm v)) := by
  let _ : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
  refine fun {_valid} {_large} ψ chart names q u aligned => ?_
  intro x ur s
  have aligned₁ := (heads.pointAligned_permute x (pop x) (panel.line x) bound q.val.2 u).mpr aligned
  have placed : ∀ v,heads.siteAligned x bound q.val.2 ur v := fun _ _ _ => aligned₁ _
  have letters := heads.active_measured_letter bound joint book square panel data ops countRead width pop ψ chart
    q u aligned
  kernel_exact (apply_raw%
    ((proj₀).bookedVertex_lifts (L := L x) (m := m) joint₀ books₀ pick actual₀ q large₀ occupied₀
      (sector₀ q) square₀ packets₀ (heads.active_point_reads bound joint book square packets₀ reads₀ q)
      (pop x) ur bound q.val.2 (valid := _valid q) (ψ := ψ x) (hp := _large x) (chart q) s)
    ((proj₀).bookedSector_row books₀ pick actual₀ q (sector₀ q)) placed (names q) letters)

end Holant.Oracle.Modular.TerminalProjectors
