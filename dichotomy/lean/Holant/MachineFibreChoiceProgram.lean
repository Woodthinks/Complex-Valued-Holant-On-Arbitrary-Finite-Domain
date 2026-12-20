import Holant.MachineFibreChoicePanel

/-! Construct the line decoder and the clear test for every occupied
choice of the compiled route site. The same packet bijections can be
used to identify the exact physical line weights. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Oracle.Transfer Many.Restart Pauli
open Oracle.Chart.Transfer Oracle.Routing Channel.Filtration.Data
open scoped Classical
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := L) (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local instance choiceProgramAlgebra (x : X) : Algebra (S x).K (J x) :=
  inferInstanceAs (Algebra (K x) (J x))
local notation "d" => Fintype.card D

variable {w : ℕ} (bound : (Fintype.card D) ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
    (l.pull Sigma.fst) heads.P heads.guardedSlot)
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (guide : ∀ x,Guide (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)) (Fintype.card D))
open Oracle.Blocks Oracle.Chart.Weyl ClassicalSum Quadratic.Mixed.WeylNetwork

variable (limited : ∀ x,(heads.choiceSite bound joint selected x).Limited (guide x) w)
  {p : X → ℕ} [∀ x,CharP (J x) (p x)] [∀ x,Algebra (J x) (Ω x)]
  {H : X → Type} [∀ x,Field (H x)] [∀ x,Fintype (H x)] [∀ x,DecidableEq (H x)]
  [∀ x,Algebra (J x) (H x)] [∀ x,CharP (H x) (p x)]
  {f : Index H} {h m k : ℕ}

local notation "R" => (heads.choicePanel bound joint width selected guide limited)
local notation "Q" => Data.TerminalAlphabet.Queries heads.P bound
local notation "active" => (heads.choiceOccupied bound joint)
local notation "A" => {q : Q // active q}
local notation "query" => (Subtype.val : A → Q)
local notation "base" => (fun q : A => Sigma.fst (Subtype.val q))
local notation "orig" => (Data.TerminalAlphabet.choiceCode (enc := enc) heads.P bound)
local notation "code" => (fun q : A => orig (Subtype.val q))

omit [(x : X) → Fintype (J x)] in
theorem choicePanel_program
    (layout : ∀ q : A,PhysicalLayout (S (base q)) d)
    (packet : PhysicalLayout.HeadPacketReads («S» := fun q : A => S (base q)) code (l.pull base) layout h)
    (ordered : ∀ q i,packet.count q ((layout q).registeredPlace i) =
      heads.pointCount (base q) ((layout q).registeredPlace i).1 ((layout q).registeredPlace i).2
        (Data.TerminalAlphabet.chosen heads.P bound q.val ((layout q).registeredPlace i).1))
    (coeff : packet.Coefficients)
    (degree : ∀ q i,(layout q).degree i ≤ d)
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (cert : ∀ q : A,∀ i,Quadratic.Mixed.WeylNetwork.Source.EdgeCertificate (packet.filled coeff q).reg (Ω (base q)) i)
    (tiles : ∀ q : A,∀ v,Fibre.TerminalComparison (packet.filled coeff q) (Ω (base q)) v)
    (data : Data.InputData enc S)
    (indexed : Extension.Indexed enc (Data.order S) l)
    (countRead : ∀ {Z : Type} {src : Z → Word} (t : Z → X) (pos : ∀ z,(S (t z)).C × Fin d),
      Computes src (fun z => enc (t z)) →
      Book.Read src (fun z => TerminalLineAlphabet.registerBook («S» := S) (a := d) (t z)) pos →
      ∀ i,Counts src (fun z => heads.pointCount (t z) (pos z).1 (pos z).2 i))
    (reads : PhysicalLayout.Reads code layout)
    (coeffRead : packet.ReadCoefficients coeff)
    (adequate : Adequate d J Ω k) (extension : Extension.Indexed enc l f)
    (extDegree : ∀ x,k ∣ Module.finrank (J x) (H x))
    (large : ∀ x,d < p x) (ψ : ∀ x,H x →ₐ[J x] Ω x)
    (pairs : ∀ q : A,Nonempty (Fibre.PanelPairs (R (base q)) q.val.2 (tiles q)))
    (exactValue : ∀ q : A,(packet.filled coeff q).value = heads.choiceValue bound joint q.val) :
    ∃ chart : ∀ q : A,Fibre.Placed (TerminalLineAlphabet.packetValid heads.P bound active
        layout packet coeff degree arity cert tiles q) (ψ (base q)) (large (base q)),
      Fibre.Generated code (f.pull base) chart ∧
      ∃ names : ∀ q,(chart q).PacketNames,
        let labels := TerminalLineAlphabet.packetNaming (l := d^2)
          heads.P heads.pointCount bound width (heads.chosen_pointCount_positive bound)
          heads.pointCount_bound query layout packet ordered chart names
        let B := liveFrame R active chart labels
        Oracle.Blocks enc (fun x => (R x).U) (fun x => (R x).V) f B ∧
        (∀ x c,(∑ u,Block.lines (B x c) u) ≠ 0 →
          (Block.clear (B x c) ↔ ∀ t,((R x).batch.trial t).accepts c)) ∧
        ∀ x c,Block.contraction (B x c) =
          algebraMap (J x) (H x) (heads.choiceValue bound joint ⟨x,c⟩) :=
  TerminalLineAlphabet.packet_program (l := d^2) heads.P heads.pointCount bound width
    (heads.choiceSite bound joint selected) guide
    (numberedRegroup (Pauli.Sites.Selection.matrixAlphabet D)) limited
    (heads.chosen_pointCount_positive bound) heads.pointCount_bound active layout packet ordered
    coeff degree arity cert tiles data heads.pRead countRead
    (heads.choice_occupied_read bound joint data indexed extension.ground arity) reads coeffRead
    adequate extension extDegree large ψ pairs (fun x z => heads.choiceValue bound joint ⟨x,z⟩)
    exactValue (fun x z => heads.choiceValue_dead bound joint ⟨x,z⟩)

end Holant.Oracle.Modular.TerminalProjectors
