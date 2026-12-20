import Holant.MachineFibreChoiceValue
import Holant.MachineRegisteredPacketEvaluation
import Holant.MachineFibreActivePackets
import Holant.ScalarCoverProbeRead

/-! The numerical packet attached to a retained position, with
the same native line index as the permuted probe on that position. -/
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

theorem active_packet_order
    {coeff : (packets₀).Coefficients} :
    letI : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
    ∀ {valid : ∀ q : A,((packets₀).filled coeff q).Valid d m (Ω (base q))}
    {large : ∀ x,d < p x} (ψ : ∀ x,L x →ₐ[J x] Ω x)
    (chart : ∀ q : A,Fibre.Placed (valid q) (ψ (base q)) (large (base q)))
    (q : A) (u : heads.PointLines (base q)) (i : Fin (chart q).A.n),
    let x := base q
    let k := (layout₀ q).registeredPlace i
    let j : Cut.Used (heads.P ⟨x,k.1⟩) := ⟨pick q k.1,actual₀ q k.1⟩
    let s := packetIndex heads.P heads.pointCount bound width pos₀ query₀ layout₀ packets₀ ord₀ chart q u
    let size := heads.active_width bound joint book square q i
    let e₀ := (finCongr size).prodCongr (finCongr size)
    ((chart q).A.Q i (s i)).map (ψ x).toRingHom =
      (((joint.selectedPacket ⟨x,k.1⟩ j.val j.property k.2
        (heads.probeAt panel bound x q.val.2 u k)).submatrix e₀ e₀).map (θ x).toRingHom) := by
  let _ : ∀ y,Algebra (J y) (Ω y) := fun y => (θ y).toRingHom.toAlgebra
  intro valid large ψ chart q u i x k j s size e₀
  let r := selectedPacketTotal (l := (Fintype.card D)^2) heads.P heads.pointCount bound q.val k
    (u k) (pos₀ q.val k)
  let Q₀ := heads.pointPacketLine joint panel ⟨x,k.1⟩ k.2 j size r
  have same : s i = r := Fin.ext rfl
  rw [same]
  change (Q₀.map (algebraMap (J x) (L x))).map (ψ x).toRingHom =
    Q₀.map (θ x).toRingHom
  ext a b
  exact (ψ x).commutes _

end Holant.Oracle.Modular.TerminalProjectors
