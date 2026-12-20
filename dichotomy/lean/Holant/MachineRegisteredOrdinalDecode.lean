import Holant.MachineRegisteredOrdinalNaming
import Holant.MachineRegisteredOrdinalSchema
import Holant.MachineRegisteredDecoderSearch

/-! Decode the numbered sector tuple from the ordinary bounded
projector search. The physical numbering outside the occupied packet
is never requested from the machine. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Oracle.RegisteredReset.Ordinal
open Book
open scoped Classical

variable {X : Type} {J : X → Type} {n m w : ℕ} {num : X → ℕ}

structure Access (enc : X → Word) (book : ∀ x,Book (J x))
    (profile : ∀ x,J x → Sizes n m) (tag : ∀ x,J x → Fin n)
    (place : ∀ x,Fin (num x) ↪ J x) (count : ∀ x,Fin (num x) → ℕ) : Prop where
  schema : Reads enc book profile
  wires : Counts enc num
  address : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (num (r y))),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Read code (fun y => book (r y)) (fun y => place (r y) (i y))
  registered : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y,J (r y)),
    Computes code (fun y => enc (r y)) → Read code (fun y => book (r y)) j →
      Tests code (fun y => j y ∈ Set.range (place (r y)))
  chosen : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y,J (r y)),
    Computes code (fun y => enc (r y)) → Read code (fun y => book (r y)) j →
      Tests code (fun y => tag (r y) (j y))
  amount : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (num (r y))),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Counts code (fun y => count (r y) (i y))

namespace Access

variable {enc : X → Word} {book : ∀ x,Book (J x)}
  {profile : ∀ x,J x → Sizes n m} {tag : ∀ x,J x → Fin n}
  {place : ∀ x,Fin (num x) ↪ J x} {count : ∀ x,Fin (num x) → ℕ}
  (h : Access enc book profile tag place count)
include h

theorem read {Y : Type} {code : Y → Word} (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    Access code (fun y => book (r y)) (fun y => profile (r y)) (fun y => tag (r y))
      (fun y => place (r y)) (fun y => count (r y)) where
  schema := h.schema.read r hr
  wires := h.wires.read r hr
  address t i ht hi := h.address (r ∘ t) i (hr.read t ht) hi
  registered t j ht hj := h.registered (r ∘ t) j (hr.read t ht) hj
  chosen t j ht hj := h.chosen (r ∘ t) j (hr.read t ht) hj
  amount t i ht hi := h.amount (r ∘ t) i (hr.read t ht) hi

variable [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)]
  (width : m ^ n ≤ w) {row : ∀ x j,Letter (profile x j)}
  (input : Tape enc (fun x => (sort (book x) (profile x) width).schema.row) row)

include input in
theorem index_read (live : ∀ x i,0 < count x i)
    {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (num (r y)))
    (hr : Computes code (fun y => enc (r y))) (hi : Counts code (fun y => (i y).val)) :
    Counts code (fun y => (packetIndex (profile (r y) (place (r y) (i y)))
      (tag (r y) (place (r y) (i y))) (live (r y) (i y))
      (row (r y) (place (r y) (i y)))).val) := by
  let j (y : Y) := place (r y) (i y)
  have hj := h.address r i hr hi
  exact packetIndex_read (h.schema.profile r j hr hj) (h.chosen r j hr hj)
    (h.schema.read_letter width input r j hr hj)
    (fun y => live (r y) (i y)) (h.amount r i hr hi)

include input in
theorem active_read (short : ∀ x i,count x i ≤
    (profile x (place x i) (tag x (place x i))).val + 1) :
    Tests enc (fun x =>
      (∀ j,j ∉ Set.range (place x) → row x j = zeroLetter (profile x j)) ∧
      (∀ i,∃ z,row x (place x i) =
        pack (profile x (place x i)) (tag x (place x i)) (short x i) z)) := by
  apply Known.and
  · apply Book.all h.schema.names
    intro Y code r j hr hj
    exact (h.registered r j hr hj).not.imp
      (blank_test (h.schema.profile r j hr hj) (h.schema.read_letter width input r j hr hj))
  · apply Book.all (Book.list_fin h.wires)
    intro Y code r i hr hi
    let j (y : Y) := place (r y) (i y)
    have hj := h.address r i hr hi.finite
    exact pack_test (h.schema.profile r j hr hj) (h.chosen r j hr hj)
      (h.schema.read_letter width input r j hr hj)
      (fun y => short (r y) (i y)) (h.amount r i hr hi.finite)

end Access
end Holant.Oracle.RegisteredReset.Ordinal

namespace Holant.Quadratic.Mixed.WeylNetwork.Setup.Tables
open Matrix Oracle Oracle.Chart Oracle.Chart.Weyl Oracle.RegisteredReset
open scoped Classical

variable {X : Type} {enc : X → Word} {J K : X → Type}
  [∀ x,Field (K x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)]
  {e : Index K} {d b n m w : ℕ} {S : ∀ x,Setup d (K x)}
  {book : ∀ x,Book (J x)} {profile : ∀ x,J x → Ordinal.Sizes n m}
  {tag : ∀ x,J x → Fin n} {place : ∀ x,Fin (S x).n ↪ J x}
  {count : ∀ x,Fin (S x).n → ℕ} {row : ∀ x j,Ordinal.Letter (profile x j)}

/-- The selected line of a valid numeral is tested against each Weyl
candidate by the stored matrix program. No decoding table is supplied. -/
theorem decode_of_ordinal_packets (tables : Tables enc e S)
    (ops : e.RingOps false (fun _ => True) enc)
    (access : Ordinal.Access enc book profile tag place count)
    (width : m ^ n ≤ w)
    (input : Tape enc (fun x => (Ordinal.sort (book x) (profile x) width).schema.row) row)
    (short : ∀ x i,count x i ≤ (profile x (place x i) (tag x (place x i))).val + 1)
    (matching : ∀ x i,(S x).register.G i × (S x).register.B i ≃ Fin (count x i))
    (hb : ∀ x v,Fintype.card (State (S x).register.p (S x).register.G v) ≤ b)
    (slot : ∀ x i,Fin (count x i) ≃ (S x).I i)
    (readQ : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (S (r y)).n)
      (j : ∀ y,Fin (count (r y) (i y))) (a b c d : ∀ y,(S (r y)).D (i y)),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Counts code (fun y => (j y).val) →
      Counts code (fun y => (Fintype.equivFin _ (a y)).val) →
      Counts code (fun y => (Fintype.equivFin _ (b y)).val) →
      Counts code (fun y => (Fintype.equivFin _ (c y)).val) →
      Counts code (fun y => (Fintype.equivFin _ (d y)).val) →
      (e.pull r).Val code (fun y => (S (r y)).Q (i y) (slot (r y) (i y) (j y))
        (a y,b y) (c y,d y)))
    (A : ∀ x (i : Fin (S x).n),(S x).I i → Matrix ((S x).D i) ((S x).D i) (K x))
    (orth : ∀ x i j k,j ≠ k → (S x).Q i j * (S x).Q i k = 0)
    (fixed : ∀ x i j,(S x).Q i j *ᵥ flat (A x i j) = flat (A x i j))
    (scales : ∀ x i z,∃ c : K x,c ≠ 0 ∧
      op ((S x).table i).P ((S x).table i).U ((S x).table i).V z =
        c • A x i (slot x i (matching x i z))) :
    Register.Decode enc e (fun x => (S x).register) (fun x => (S x).letters)
      (fun x => (S x).register.ordinalNaming (place x) (profile x) (tag x)
        (count x) (short x) (matching x) (S x).small (hb x)) row := by
  let live (x : X) := (S x).register.ordinalPacketLive (count x) (matching x)
  let numeral (x : X) (i : Fin (S x).n) :=
    Ordinal.packetIndex (profile x (place x i)) (tag x (place x i))
      (live x i) (row x (place x i))
  refine tables.decode_of_physical_packets ops (fun x i => slot x i (numeral x i))
    ?_ ?_ A (fun x i => (matching x i).trans (slot x i)) orth fixed scales ?_
  · apply (access.active_read width input short).iff
    intro x
    exact ((S x).register.physicalNaming_active_packets (place x) (matching x)
      (fun i => Ordinal.pack (profile x (place x i)) (tag x (place x i)) (short x i))
      (fun j => Ordinal.zeroLetter (profile x j)) (S x).small (hb x) (row x)).symm
  · intro Y code r i a b c d hr hi ha hb hc hd
    exact readQ r i (fun y => numeral (r y) (i y)) a b c d hr hi
      (access.index_read width input live r i hr hi) ha hb hc hd
  · intro x z decoded i
    exact congrArg (slot x i) ((S x).register.ordinalNaming_index (place x) (profile x)
      (tag x) (count x) (short x) (matching x) (S x).small (hb x) (row x) z decoded i)

end Holant.Quadratic.Mixed.WeylNetwork.Setup.Tables
