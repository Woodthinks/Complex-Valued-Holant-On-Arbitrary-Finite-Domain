import Holant.MachineRegisteredScaledVertex
import Holant.MachineFibrePacketNames

/-! An aligned direct row decodes to exactly the selected packet index.
The common vertex lifts therefore give both the line and its support. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace Holant.Channel.Filtration.Data.TerminalLineAlphabet
open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Chart.Weyl Oracle.Routing ClassicalSum
  Quadratic.Mixed Quadratic.Mixed.WeylNetwork
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq portFinite portDecidable

variable {X D Y : Type} [Fintype D] {enc : X → Word} {code : Y → Word}
  {S : X → Data D} {K L Ω : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Field (Ω x)]
  [∀ x,Algebra (K x) (L x)] [∀ x,Algebra (K x) (Ω x)] {p : X → ℕ} [∀ x,CharP (L x) (p x)]
  {e : Oracle.Index K} {f : Oracle.Index L} {d a l w h m : ℕ} [NeZero d] [NeZero l]
  (P : ∀ q : HeadRequest S,Fin d → Matrix D D (K q.1))
  (lineCount : ∀ x,(S x).C → Fin a → Fin d → ℕ)
  (bound : d ≤ w) (width : max 1 (d*l) ≤ w)
  (positive : ∀ q : TerminalAlphabet.Queries P bound,∀ k : (S q.1).C × Fin a,
    0 < lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1))
  (small : ∀ x k i j,lineCount x k i j ≤ l)
  (q : Y → TerminalAlphabet.Queries P bound)
  (layout : ∀ y,PhysicalLayout (S (q y).1) a)
  (packet : PhysicalLayout.HeadPacketReads (S := fun y => S (q y).1)
    code (e.pull (fun y => (q y).1)) layout h)
  (ordered : ∀ y i,packet.count y ((layout y).registeredPlace i) =
    lineCount (q y).1 ((layout y).registeredPlace i).1 ((layout y).registeredPlace i).2
      (TerminalAlphabet.chosen P bound (q y) ((layout y).registeredPlace i).1))
  {coeff : packet.Coefficients}
  {c : ∀ y,(packet.filled coeff y).Valid d m (Ω (q y).1)}
  {θ : ∀ x,L x →ₐ[K x] Ω x} {hp : ∀ x,d < p x}
  (F : ∀ y,Fibre.Placed (c y) (θ (q y).1) (hp (q y).1))
  (names : ∀ y,(F y).PacketNames)


local notation "N" => (packetNaming P lineCount bound width positive small q layout packet ordered F names)
local notation "M" => (lineMatching P lineCount bound q layout packet ordered F names)
local notation "V" => (sort (l := l) P lineCount width)


variable [∀ x,DecidableEq (L x)] (y : Y)
  (single : ∀ k : (S (q y).1).C × Fin a,k ∉ Set.range ((layout y).registeredPlaceCast rfl) →
    lineCount (q y).1 k.1 k.2 (TerminalAlphabet.chosen P bound (q y) k.1) = 1)
  (u : ClassicalSum.Tuple (Routing.Alphabet w) ((sort (l := l) P lineCount width) (q y).1).sort)

def packetIndex (i : Fin (F y).A.n) : (F y).A.I i :=
  let k := (layout y).registeredPlace i
  packetNumber P lineCount bound q layout packet ordered F y i
    (selectedPacketTotal (l := l) P lineCount bound (q y) k (u k) (positive (q y) k))

omit [∀ x,DecidableEq (L x)] in
theorem packetIndex_decoded (z : Label (F y).A.register.G (F y).A.register.B)
    (decoded : (N y).decode u = some z) (i : Fin (F y).A.n) :
    (names y).matching i (z i) =
      packetIndex P lineCount bound width positive q layout packet ordered F y u i := by
  let k := (layout y).registeredPlace i
  have eq : u k = selectedPacketCode (l := l) P lineCount bound (q y) k
      (small _ _ _ _) (M y i (z i)) :=
    packetNaming_decoded_at P lineCount bound width positive small q layout packet ordered F names y u z decoded i
  change _ = packetNumber P lineCount bound q layout packet ordered F y i
    (selectedPacketTotal (l := l) P lineCount bound (q y) k (u k) (positive (q y) k))
  rw [eq,selectedPacketTotal_code]
  exact ((packetNumber P lineCount bound q layout packet ordered F y i).apply_symm_apply _).symm

include single in
theorem packetNaming_zero
    (wrong : ¬ ∀ k,SameSector (l := l) P lineCount bound (q y) k (u k)) :
    ((F y).A.register.assemble (N y)).line u = 0 := by
  have miss : (N y).decode u = none := by
    cases eq : (N y).decode u with
    | none => rfl
    | some z =>
      exact (wrong ((packetNaming_active P lineCount bound width positive small q layout packet ordered
        F names y single u).mp (by rw [eq]; rfl))).elim
  have off : ((F y).A.register.assemble (N y)).decode u = none := miss
  simp only [Frame.line,off]

include single in
theorem packetNaming_lifts {R : Type} [Field R] (φ : L (q y).1 →+* R) (ν : Descent.Place R)
    (expect : Fin (F y).A.register.v → ℂ) (test : Fin (F y).A.register.v → Prop)
    (aligned : ∀ k,SameSector (l := l) P lineCount bound (q y) k (u k))
    (lifts : (F y).ScaledVertexLifts φ ν
      (packetIndex P lineCount bound width positive q layout packet ordered F y u) expect test) :
    let value := ((F y).A.register.assemble (N y)).line u
    ∃ a : ν.A, ν.A.subtype a = ∏ v,expect v ∧ ν.reduce a = φ value ∧
      (value ≠ 0 ↔ ∀ v,test v) := by
  have live := (packetNaming_active P lineCount bound width positive small q layout packet ordered
    F names y single u).mpr aligned
  obtain ⟨z,read⟩ := Option.isSome_iff_exists.mp live
  have product := lifts.product (names y) (N y) z
    (packetIndex_decoded P lineCount bound width positive small q layout packet ordered F names y u z read)
  rw [← ((N y).inverse u z).mp read] at product
  exact product

end Holant.Channel.Filtration.Data.TerminalLineAlphabet
