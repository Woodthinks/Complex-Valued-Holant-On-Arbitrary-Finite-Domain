import Holant.MachineFibreActivePanel
import Holant.MachineFibrePacketDecoder
import Holant.MachineFibrePacketPull

/-! The selected terminal sector, registered line labels and numerical
guide are the three parts of one panel. On an inactive choice the block
is empty, so no physical layout is needed there. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace Holant.Channel.Filtration.Data.TerminalLineAlphabet
open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Chart.Weyl Oracle.Blocks Oracle.Routing
  Oracle.Tour ClassicalSum Quadratic.Mixed.WeylNetwork
open scoped Classical
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] {enc : X → Word}
  {S : X → Data D} {K L Ω : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Field (Ω x)]
  [∀ x,Algebra (K x) (L x)] [∀ x,Algebra (K x) (Ω x)] {p : X → ℕ}
  [∀ x,CharP (K x) (p x)] [∀ x,CharP (L x) (p x)]
  [∀ x,DecidableEq (K x)] [∀ x,DecidableEq (L x)] [∀ x,Fintype (L x)]
  {e : Oracle.Index K} {f : Oracle.Index L} {d a l w h m k r : ℕ} [NeZero d] [NeZero l]
  (P : ∀ q : HeadRequest S,Fin d → Matrix D D (K q.1))
  (lineCount : ∀ x,(S x).C → Fin a → Fin d → ℕ)
  (bound : d ≤ w) (width : max 1 (d*l) ≤ w)
  {n : X → ℕ}
  (site : ∀ x,Transfer.Site (TerminalAlphabet.sort P bound x) (n x) d r (K x))
  (guide : ∀ x,Guide (n x) d)
  (π : Equiv.Perm (Fin r × Fin r)) (limited : ∀ x,(site x).Limited (guide x) w)

def packetPanel (x : X) : Panel w :=
  (site x).panelRegrouped (sort (l := l) P lineCount width x) (guide x) π (limited x)

variable (positive : ∀ q : TerminalAlphabet.Queries P bound,∀ k : (S q.1).C × Fin a,
    0 < lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1))
  (small : ∀ x k i j,lineCount x k i j ≤ l)
  (active : TerminalAlphabet.Queries P bound → Prop)
  (layout : ∀ q : {q // active q},PhysicalLayout (S q.val.1) a)
  (packet : PhysicalLayout.HeadPacketReads (S := fun q : {q // active q} => S q.val.1)
    (activeCode (TerminalAlphabet.sort P bound) active enc) (e.pull (fun q => q.val.1)) layout h)
  (ordered : ∀ q i,packet.count q ((layout q).registeredPlace i) =
    lineCount q.val.1 ((layout q).registeredPlace i).1 ((layout q).registeredPlace i).2
      (TerminalAlphabet.chosen P bound q.val ((layout q).registeredPlace i).1))
  (coeff : packet.Coefficients)
  (degree : ∀ q i,(layout q).degree i ≤ d)
  (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
  (cert : ∀ q : {q // active q},∀ i,Source.EdgeCertificate (packet.filled coeff q).reg (Ω q.val.1) i)
  (tiles : ∀ q : {q // active q},∀ v,Fibre.TerminalComparison (packet.filled coeff q) (Ω q.val.1) v)

abbrev packetValid (q : {q // active q}) :
    (packet.filled coeff q).Valid d (m*a) (Ω q.val.1) :=
  Fibre.valid_of_terminal_comparisons (packet.filled_bounded coeff q (degree q) (arity q.val.1))
    (cert q) (tiles q)

local notation "U" => (TerminalAlphabet.sort P bound)
local notation "R" => (packetPanel P lineCount bound width site guide π limited)
local notation "A" => (Active U active)
local notation "η" => (Oracle.Blocks.origin U active)
local notation "q₀" => (Subtype.val : A → TerminalAlphabet.Queries P bound)
local notation "c" => (packetValid P bound active layout packet coeff degree arity cert tiles)

/-- Produce the block and both entry programs. Return the actual chart
and line bijection, which the physical support and scalar proofs use. -/
theorem packet_program
    (data : InputData enc S)
    (pRead : ∀ i,MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun q => P q i))
    (countRead : ∀ {Z : Type} {src : Z → Word} (t : Z → X) (pos : ∀ z,(S (t z)).C × Fin a),
      Computes src (fun z => enc (t z)) → Read src (fun z => registerBook (S := S) (a := a) (t z)) pos →
      ∀ i,Counts src (fun z => lineCount (t z) (pos z).1 (pos z).2 i))
    (activeRead : Tests (queryCode U enc) active)
    (reads : PhysicalLayout.Reads (activeCode U active enc) layout)
    (coeffRead : packet.ReadCoefficients coeff)
    (adequate : Adequate d K Ω k) (extension : Extension.Indexed enc e f)
    (extDegree : ∀ x,k ∣ Module.finrank (K x) (L x))
    (large : ∀ x,d < p x) (θ : ∀ x,L x →ₐ[K x] Ω x)
    (pairs : ∀ q : A,Nonempty (Fibre.PanelPairs (R q.val.1) q.val.2 (tiles q)))
    (value : ∀ x,(R x).choice → K x)
    (exactValue : ∀ q : A,(packet.filled coeff q).value = value q.val.1 q.val.2)
    (deadValue : ∀ x z,¬ active ⟨x,z⟩ → value x z = 0) :
    ∃ F : ∀ q : A,Fibre.Placed (c q) (θ q.val.1) (large q.val.1),
      Fibre.Generated (activeCode U active enc) (f.pull η) F ∧
      ∃ names : ∀ q,(F q).PacketNames,
        let N := packetNaming P lineCount bound width positive small q₀ layout packet ordered F names
        let B := liveFrame R active F N
        Oracle.Blocks enc (fun x => (R x).U) (fun x => (R x).V) f B ∧
        (∀ x z,(∑ u,Block.lines (B x z) u) ≠ 0 →
          (Block.clear (B x z) ↔ ∀ t,((R x).batch.trial t).accepts z)) ∧
        ∀ x z,Block.contraction (B x z) = algebraMap (K x) (L x) (value x z) := by
  have base : Computes (activeCode U active enc) (fun q => enc (η q)) := .first _ _
  have ext := extension.read η base
  have access := packet.filled_access coeff reads ext.ground coeffRead
  obtain ⟨F,generated,dual⟩ := access.generatePackets c (packet.observed reads ext.ground)
    (adequate.read η) ext (fun q => extDegree (η q)) (fun q => large (η q)) (fun q => θ (η q))
  let names := fun q : A => Classical.choice ((F q).packetNames (dual q))
  let N := packetNaming P lineCount bound width positive small q₀ layout packet ordered F names
  refine ⟨F,generated,names,?_⟩
  refine active_panel R active F N activeRead generated extension.field ?_ (NeZero.pos d)
    tiles pairs value exactValue deadValue
  intro Y code t row ht hr
  exact packet_decode P lineCount bound width positive small q₀ layout packet ordered F names
    data extension.ground pRead countRead (.identity _) reads extension generated t row ht hr

end Holant.Channel.Filtration.Data.TerminalLineAlphabet
