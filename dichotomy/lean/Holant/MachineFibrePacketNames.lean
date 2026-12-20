import Holant.MachineFibrePacketDecoder
import Holant.MachineRegisteredPhysicalLines

/-! An encoded line names its selected packet on every retained wire.
All remaining positions have the unique identity code in the sector. -/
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

theorem packetNaming_active (y : Y)
    (single : ∀ k : (S (q y).1).C × Fin a,k ∉ Set.range ((layout y).registeredPlaceCast rfl) →
      lineCount (q y).1 k.1 k.2 (TerminalAlphabet.chosen P bound (q y) k.1) = 1)
    (u : ClassicalSum.Tuple (Routing.Alphabet w) (V (q y).1).sort) :
    ((N y).decode u).isSome = true ↔
      ∀ k,SameSector (l := l) P lineCount bound (q y) k (u k) :=
  directNaming_active (l := l) P lineCount bound (q y) positive (F y).A.register
    ((layout y).registeredPlaceCast rfl) (fun _ => small _ _ _ _) (M y)
    (F y).A.small (lineViewBound P bound q layout packet F y) single u

theorem packetNaming_encode (y : Y)
    (z : Label (F y).A.register.G (F y).A.register.B) (i : Fin (F y).A.n) :
    (N y).encode z ((layout y).registeredPlace i) =
      selectedPacketCode (l := l) P lineCount bound (q y) ((layout y).registeredPlace i)
        (small _ _ _ _) (M y i (z i)) := by
  exact (F y).A.register.physicalNaming_at
    (A := fun k => Fin (keys (l := l) P lineCount (q y).1 k).length)
    ((layout y).registeredPlaceCast rfl)
    (fun j => (M y j).toEmbedding.trans (selectedPacketCode (l := l) P lineCount bound (q y)
      ((layout y).registeredPlace j) (small _ _ _ _)))
    (queryIdentityDefault P lineCount bound width positive (q y))
    (F y).A.small (lineViewBound P bound q layout packet F y) z i

theorem packetNaming_outside (y : Y)
    (z : Label (F y).A.register.G (F y).A.register.B) (k : (S (q y).1).C × Fin a)
    (absent : k ∉ Set.range ((layout y).registeredPlaceCast rfl)) :
    (N y).encode z k = identityRow (l := l) P lineCount bound (q y) positive k := by
  exact (F y).A.register.physicalNaming_outside
    (A := fun k => Fin (keys (l := l) P lineCount (q y).1 k).length)
    ((layout y).registeredPlaceCast rfl)
    (fun j => (M y j).toEmbedding.trans (selectedPacketCode (l := l) P lineCount bound (q y)
      ((layout y).registeredPlace j) (small _ _ _ _)))
    (queryIdentityDefault P lineCount bound width positive (q y))
    (F y).A.small (lineViewBound P bound q layout packet F y) z k absent

theorem packetNaming_decoded_at (y : Y)
    (u : ClassicalSum.Tuple (Routing.Alphabet w) (V (q y).1).sort)
    (z : Label (F y).A.register.G (F y).A.register.B)
    (decoded : (N y).decode u = some z) (i : Fin (F y).A.n) :
    u (((layout y).registeredPlaceCast rfl) i) =
      selectedPacketCode (l := l) P lineCount bound (q y) ((layout y).registeredPlace i)
        (small _ _ _ _) (M y i (z i)) := by
  rw [((N y).inverse u z).mp decoded]
  exact packetNaming_encode P lineCount bound width positive small q layout packet ordered F names y z i

theorem packetNaming_decoded_outside (y : Y)
    (u : ClassicalSum.Tuple (Routing.Alphabet w) (V (q y).1).sort)
    (z : Label (F y).A.register.G (F y).A.register.B)
    (decoded : (N y).decode u = some z) (k : (S (q y).1).C × Fin a)
    (absent : k ∉ Set.range ((layout y).registeredPlaceCast rfl)) :
    u k = identityRow (l := l) P lineCount bound (q y) positive k := by
  rw [((N y).inverse u z).mp decoded]
  exact packetNaming_outside P lineCount bound width positive small q layout packet ordered F names
    y z k absent

end Holant.Channel.Filtration.Data.TerminalLineAlphabet
