import Holant.MachineFibreChoiceValue
import Holant.MachineRegisteredPacketEvaluation
import Holant.MachineRegisteredEvaluation
import Holant.MachineRegisteredDeadChoice
import Holant.MachineFibreActiveCount
import Holant.MachineFibreActivePackets

/-! Apply the physical packet evaluation in the numerical register order.
The occupancy predicate also handles an entirely blank fibre. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Oracle.Book UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N E) (z x).2}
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
local notation "layout₀" => (heads.activeLayout bound joint book square)

open Data.TerminalLineAlphabet Quadratic.Mixed.WeylNetwork
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

local notation "query₀" => (Subtype.val : A → Q)
local notation "pos₀" => (heads.chosen_pointCount_positive bound)
local notation "small₀" => heads.pointCount_bound

variable (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  {L : X → Type} [∀ x,Field (L x)] [∀ x,DecidableEq (L x)] [∀ x,Algebra (J x) (L x)]
  [∀ x,CharP (L x) (p x)] {m : ℕ}

theorem active_evaluates_line
    (packet : Data.PhysicalLayout.HeadPacketReads («S» := fun q : A => S (base q))
      code (l.pull base) layout₀ d)
    (ordered : ∀ q : A,∀ i,packet.count q ((layout₀ q).registeredPlace i) =
      heads.pointCount (base q) ((layout₀ q).registeredPlace i).1
        ((layout₀ q).registeredPlace i).2 (pick q ((layout₀ q).registeredPlace i).1))
    {coeff : packet.Coefficients} :
    letI : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
    ∀ {valid : ∀ q : A,(packet.filled coeff q).Valid d m (Ω (base q))}
    {large : ∀ x,d < p x} (ψ : ∀ x,L x →ₐ[J x] Ω x)
    (chart : ∀ q : A,Fibre.Placed (valid q) (ψ (base q)) (large (base q)))
    (names : ∀ q,(chart q).PacketNames)

    (q : A) (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨base q,c⟩).length)
    (line : heads.PointOrder (base q)) (u : heads.PointLines (base q))
    (_lifts : heads.pointAligned (base q) bound q.val.2 u →
      let x := base q
      let ur := heads.permuteRow x pop line u
      let s := packetIndex heads.P heads.pointCount bound width pos₀ query₀ layout₀ packet ordered chart q u
      (chart q).ScaledVertexLifts (ψ x).toRingHom (model x).model.place s
        (fun v => heads.pointExpectation x pop (heads.bookInput book x) q.val.2 ur ((S x).nodes.order.symm v))
        (fun v => heads.pointSiteTest x pop bound (heads.bookInput book x) q.val.2 ur ((S x).nodes.order.symm v))),
    let x := base q
    let labels := packetNaming heads.P heads.pointCount bound width pos₀ small₀ query₀ layout₀
      packet ordered chart names q
    heads.EvaluatesLine x pop line bound (heads.bookInput book x) q.val.2 u
      ((ψ x).toRingHom (((chart q).A.register.assemble labels).line u)) := by
  let _ : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
  intro valid large ψ chart names q pop line u lifts
  let x := base q
  let ur := heads.permuteRow x pop line u
  let expect := fun v => heads.pointExpectation x pop (heads.bookInput book x) q.val.2 ur
    ((S x).nodes.order.symm v)
  let test := fun v => heads.pointSiteTest x pop bound (heads.bookInput book x) q.val.2 ur
    ((S x).nodes.order.symm v)
  have one := heads.active_count_outside bound joint book square q
  by_cases aligned : heads.pointAligned x bound q.val.2 u
  · exact heads.evaluatesLine_product x pop line bound (heads.bookInput book x) q.val.2 u aligned
      (ψ x).toRingHom _
      (packetNaming_lifts heads.P heads.pointCount bound width pos₀ small₀ query₀ layout₀
        packet ordered chart names q one u (ψ x).toRingHom (model x).model.place expect test
        aligned (lifts aligned))
  · dsimp only
    rw [packetNaming_zero heads.P heads.pointCount bound width pos₀ small₀ query₀ layout₀
      packet ordered chart names q one u aligned,map_zero]
    exact heads.evaluatesLine_misaligned x pop line bound (heads.bookInput book x) q.val.2 u aligned

theorem inactive_evaluates_line (x : X)
    (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
    (line : heads.PointOrder x) (q : heads.PointBlocks x) (u : heads.PointLines x)
    (dead : ¬ heads.choiceOccupied bound joint ⟨x,q⟩)
    (large : (Fintype.card D)^2 < p x) :
    heads.EvaluatesLine x pop line bound (heads.bookInput book x) q u 0 := by
  by_cases aligned : heads.pointAligned x bound q u
  · have h := heads.pointRatio_dead book x pop bound q (heads.permuteRow x pop line u) joint large
      ((heads.pointAligned_permute x pop line bound q u).mpr aligned) dead
    exact ⟨⟨fun h => (h rfl).elim,fun tests => (h.2 tests).elim⟩,
      fun _ => ⟨0,(map_zero _).trans h.1.symm,map_zero _⟩⟩
  · exact heads.evaluatesLine_misaligned x pop line bound (heads.bookInput book x) q u aligned

end Holant.Oracle.Modular.TerminalProjectors
