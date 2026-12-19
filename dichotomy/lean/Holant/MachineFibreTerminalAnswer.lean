import Holant.MachineFibreTerminalQuery
import Holant.PackedPhysicalFibreWiring
import Holant.MachineTerminalFibreValidity
import Holant.MachineFibreBondLayout

/-! Feed the very same sector chosen by the route alphabet to the packet
reader and the joint numerical solver. The two inputs to the validity
proof are per-edge line certificates and per-vertex terminal comparisons. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace Holant.Channel.Filtration.Data.TerminalAlphabet
open Matrix Oracle Oracle.Book Oracle.Chart PhysicalLayout
open scoped Classical

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {L : X → Type} [∀ x, Field (L x)] {e : Oracle.Index L} {n w a b : ℕ} [NeZero n]
  (P : ∀ q : HeadRequest S, Fin n → Matrix D D (L q.1)) (bound : n ≤ w)
  (data : InputData enc S) (ops : e.RingOps false (fun _ => True) enc)
  (entries : ∀ j,MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun q => P q j))

include data ops entries in
theorem known_sector {Y : Type} {code : Y → Word} (r : Y → Queries P bound)
    (k : ∀ y,(S (r y).1).C × Fin a)
    (hr : Computes code (fun y => choiceCode (enc := enc) P bound (r y)))
    (hk : Read code (fun y => (S (r y).1).wires.prod (Book.fin a)) k) :
    Known false (fun _ => True) code (fun y => chosen P bound (r y) (k y).1) := by
  have h := read_chosen P bound data ops entries r _ hr (Book.left hk)
  exact Known.finite (fun j => h.eq (Builds.const _ (Tape.number j)) (fun _ => Tape.number_unique))

/-- Fixed-head numerical tables suffice. The index of the chosen head
is read once from the sorted row and controls both lookups. -/
def selectedPackets
    (data' : InputData enc S) (ops' : e.RingOps false (fun _ => True) enc)
    (entries' : ∀ j,MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun q => P q j))
    (index : Oracle.Index (fun x => (S x).K))
    (G : ∀ q : Queries P bound, PhysicalLayout (S q.1) a)
    (count : ∀ x, (S x).C × Fin a → Fin n → ℕ)
    (table : ∀ x, (S x).C × Fin a → Fin n → ℕ → Relay.Label (Fin b) (S x).K)
    (width : ∀ q i, (G q).regDegree i ≤ b)
    (line : ∀ q (i : Fin (G q).regBook.entries.length),
      let k := (G q).registeredPlace i
      Fin (count q.1 k (chosen P bound q k.1)) → Relay.Label (Fin ((G q).regDegree i)) (S q.1).K)
    (same : ∀ q i j, let k := (G q).registeredPlace i
      table q.1 k (chosen P bound q k.1) j.val =
        Propagation.pack (by simpa using width q i) (line q i j))
    (hc : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (k : ∀ y,(S (r y)).C × Fin a),
      Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).wires.prod (Book.fin a)) k →
      ∀ s, Counts code (fun y => count (r y) (k y) s))
    (ht : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (k : ∀ y,(S (r y)).C × Fin a) (j : Y → ℕ),
      Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).wires.prod (Book.fin a)) k →
      Counts code j → ∀ s, MatRead code (index.pull r) (fun y => table (r y) (k y) s (j y))) :
    HeadPacketReads (S := fun q => S q.1) (choiceCode (enc := enc) P bound)
      (index.pull Sigma.fst) G b where
  count q k := count q.1 k (chosen P bound q k.1)
  width := width
  line := line
  readCount r k hr hk :=
    (known_sector P bound data' ops' entries' r k hr hk).branch
      (fun s y => Encoding.unary (count (r y).1 (k y) s)) (hc (fun y => (r y).1) k hr.fst hk)
  readLine r i j hr hk hj := by
    let k := fun y => (G (r y)).registeredPlace (i y)
    let t := fun y => (j y).val
    have head := known_sector P bound data' ops' entries' r k hr hk
    have h := ht (fun y => (r y).1) k t hr.fst hk hj
    intro u v
    have selected : (index.pull (fun y => (r y).1)).Item false (fun _ => True) _
        (fun y => table (r y).1 (k y) (chosen P bound (r y) (k y).1) (t y) u v) :=
      head.branch (fun s y => Encoding.unary
        (index.slot (r y).1 (table (r y).1 (k y) s (t y) u v)).val) (fun s => h s u v)
    exact selected.cong fun y => congrFun (congrFun (same (r y) (i y) (j y)) u) v

end Holant.Channel.Filtration.Data.TerminalAlphabet

namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Oracle Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
    {e : Oracle.Index (fun x => (S x).K)} {a w m : ℕ} {B : ∀ x,BondLayout (S x) a}
    (P : HeadPacketReads enc e (fun x => (B x).layout) w)
    {T : ∀ x,(S x).C → Type}
    (coord : ∀ x i, T x i ≃ (B x).layout.SlotWord i)
    (F : ∀ x v,(∀ i : (S x).I v,T x (Physical.edge (S x).pin v i)) → (S x).K)

abbrev joint (x : X) := (B x).layout.jointFibre (P.line x) (coord x) (F x)

variable [∀ x i,Fintype (T x i)]
    {Ω : X → Type} [∀ x,Field (Ω x)] [∀ x,Algebra (S x).K (Ω x)]
    [∀ x,IsAlgClosed (Ω x)] {p : X → ℕ}
    [∀ x,Fact (p x).Prime] [∀ x,CharP (S x).K (p x)]

theorem answer_of_comparisons (h : BondLayout.Reads enc B) (ops : e.RingOps false (fun _ => True) enc)
    (read : P.ReadCoefficients (P.jointEntries coord F))
    (bounds : ∀ x,(P.joint coord F x).Bounded w m)
    (packets : ∀ x i,Source.EdgeCertificate (P.joint coord F x).reg (Ω x) i)
    (compare : ∀ x v,Fibre.TerminalComparison (P.joint coord F x) (Ω x) v)
    (hp : ∀ x,w < p x) :
    e.Item false (fun _ => True) enc (fun x =>
      ∑ y : ∀ j,T x j, ∏ v,F x v (fun i => y (Physical.edge (S x).pin v i))) :=
  P.joint_answer coord F h.physical ops read
    (fun x => Fibre.valid_of_terminal_comparisons (bounds x) (packets x) (compare x)) hp

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
