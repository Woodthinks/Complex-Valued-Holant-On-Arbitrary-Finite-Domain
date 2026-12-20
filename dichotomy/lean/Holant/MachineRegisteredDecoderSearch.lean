import Holant.MachineRegisteredSearch
import Holant.MachineWeylDimension
import Holant.MachineWeylPermutation
import Holant.MachineRegisterDecoder

/-! Decode a physical packet word by searching its bounded Weyl labels.
The caller supplies the projector comparison for one candidate; the
search and all group-coordinate reads are compiled uniformly. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Setup.Tables
open Oracle Oracle.Chart.Weyl
open scoped Classical

variable {X : Type} {enc : X → Word} {L K : X → Type}
  [∀ x,Field (K x)] {e : Index K} {d b : ℕ}
  {S : ∀ x,Setup d (K x)} {N : ∀ x,(S x).register.Naming (L x) d b}
  {l : ∀ x,L x} (tables : Tables enc e S)

abbrev LineCoordinates {k : Type} [Field k] (s : Setup d k) (i : Fin s.n) :=
  (s.table i).tag.1.T × (s.table i).tag.2.T

include tables in
/-- A local candidate search gives both group components required by
the production line reader. -/
theorem decode_of_packet_search
    (active : Tests enc (fun x => ((N x).decode (l x)).isSome = true))
    (candidate : ∀ x (i : Fin (S x).n),Fin
      (Fintype.card (LineCoordinates (S x) i)) → Prop)
    (test : ∀ {Y : Type} {code : Y → Word} (t : Y → X)
      (i : ∀ y,Fin (S (t y)).n)
      (j : ∀ y,Fin (Fintype.card (LineCoordinates (S (t y)) (i y)))),
      Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
      Counts code (fun y => (j y).val) → Tests code (fun y => candidate (t y) (i y) (j y)))
    (correct : ∀ x (z : Label (S x).register.G (S x).register.B),
      (N x).decode (l x) = some z → ∀ i j,
        candidate x i j ↔ j = Fintype.equivFin (LineCoordinates (S x) i) (z i)) :
    Register.Decode enc e (fun x => (S x).register) (fun x => (S x).letters) N l := by
  apply tables.decode active
  intro Y code t z ht decoded Z src r i hr hi
  let W := fun y => S (t (r y))
  let count (y : Z) := Fintype.card (LineCoordinates (W y) (i y))
  let goal (y : Z) : Fin (count y) := Fintype.equivFin (LineCoordinates (W y) (i y)) (z (r y) (i y))
  let window := tables (t ∘ r) i (ht.read r hr) hi
  have counts : Counts src count := window.tag.number
    (fun tag => Fintype.card (tag.1.T × tag.2.T))
  have found := Oracle.find_unique_index counts
    (fun y j => candidate (t (r y)) (i y) j)
    (fun u j hu hj => test (t ∘ r ∘ u) (fun y => i (u y)) j
      ((ht.read r hr).read u hu) (hi.read u hu) hj)
    goal (fun y j => correct (t (r y)) (z (r y)) (decoded (r y)) (i y) j)
  have typed := window.tag.typed (A := fun tag : Choice d => tag.1.T × tag.2.T)
    (a := fun y => z (r y) (i y)) found (d := d*d) (fun y => by
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul (Catalogue.bound _) (Catalogue.bound _))
  constructor
  · exact typed.number (fun pair => (Fintype.equivFin _ pair.2.1).val)
  · exact typed.number (fun pair => (Fintype.equivFin _ pair.2.2).val)

end Holant.Quadratic.Mixed.WeylNetwork.Setup.Tables

namespace Holant.Quadratic.Mixed.WeylNetwork.Setup.Tables
open Oracle Oracle.Chart Oracle.Chart.Weyl Matrix
open scoped Classical

variable {X : Type} {enc : X → Word} {L K : X → Type}
  [∀ x,Field (K x)] {e : Index K} {d b : ℕ}
  {S : ∀ x,Setup d (K x)} {N : ∀ x,(S x).register.Naming (L x) d b}
  {l : ∀ x,L x} (tables : Tables enc e S)
  (ops : e.RingOps false (fun _ => True) enc)
  (selected : ∀ x (i : Fin (S x).n),(S x).I i)

include tables ops in
/-- Compile the selected actual packet line against the searched chart.
The packet reader is the local entry interface implemented by
`HeadPacketReads.line_entry`. -/
theorem decode_of_physical_packets
    (active : Tests enc (fun x => ((N x).decode (l x)).isSome = true))
    (readQ : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (S (r y)).n)
      (a b c d : ∀ y,(S (r y)).D (i y)), Computes code (fun y => enc (r y)) →
      Counts code (fun y => (i y).val) →
      Counts code (fun y => (Fintype.equivFin _ (a y)).val) →
      Counts code (fun y => (Fintype.equivFin _ (b y)).val) →
      Counts code (fun y => (Fintype.equivFin _ (c y)).val) →
      Counts code (fun y => (Fintype.equivFin _ (d y)).val) →
      (e.pull r).Val code (fun y => (S (r y)).Q (i y) (selected (r y) (i y))
        (a y,b y) (c y,d y)))
    (A : ∀ x (i : Fin (S x).n),(S x).I i → Matrix ((S x).D i) ((S x).D i) (K x))
    (matching : ∀ x i,(S x).register.G i × (S x).register.B i ≃ (S x).I i)
    (orth : ∀ x i j k,j ≠ k → (S x).Q i j * (S x).Q i k = 0)
    (fixed : ∀ x i j,(S x).Q i j *ᵥ flat (A x i j) = flat (A x i j))
    (scales : ∀ x i z,∃ c : K x,c ≠ 0 ∧
      op ((S x).table i).P ((S x).table i).U ((S x).table i).V z =
        c • A x i (matching x i z))
    (names : ∀ x (z : Label (S x).register.G (S x).register.B),
      (N x).decode (l x) = some z → ∀ i,selected x i = matching x i (z i)) :
    Register.Decode enc e (fun x => (S x).register) (fun x => (S x).letters) N l := by
  let candidate (x : X) (i : Fin (S x).n)
      (j : Fin (Fintype.card (LineCoordinates (S x) i))) :=
    let z := (Fintype.equivFin (LineCoordinates (S x) i)).symm j
    (S x).Q i (selected x i) *ᵥ flat
      (op ((S x).table i).P ((S x).table i).U ((S x).table i).V z) =
      flat (op ((S x).table i).P ((S x).table i).U ((S x).table i).V z)
  apply tables.decode_of_packet_search active candidate
  · intro Y code r i j hr hi hj
    let window := tables r i hr hi
    let z (y : Y) := (Fintype.equivFin (LineCoordinates (S (r y)) (i y))).symm (j y)
    have hnum : Counts code (fun y => (Fintype.equivFin _ (z y)).val) := by
      simpa only [z,Equiv.apply_symm_apply] using hj
    have typed := window.tag.typed (A := fun tag : Choice d => tag.1.T × tag.2.T)
      (a := z) hnum (d := d*d) (fun y => by
        rw [Fintype.card_prod]
        exact Nat.mul_le_mul (Catalogue.bound _) (Catalogue.bound _))
    have ha := typed.number (fun z => (Fintype.equivFin _ z.2.1).val)
    have hb := typed.number (fun z => (Fintype.equivFin _ z.2.2).val)
    apply packet_fixed_test_varying (ops.read r hr) window.width
    · intro Z src t a b c d ht ha hb hc hd
      exact readQ (r ∘ t) (fun y => i (t y)) a b c d (hr.read t ht)
        (hi.read t ht) ha hb hc hd
    · intro Z src t a b ht haa hbb
      exact Table.read_op_entry (window.read t ht) (ops.read (r ∘ t) (hr.read t ht))
        (fun y => (z (t y)).1) (fun y => (z (t y)).2)
        (ha.read t ht) (hb.read t ht) a b haa hbb
  · intro x z decoded i j
    let t := (Fintype.equivFin (LineCoordinates (S x) i)).symm j
    obtain ⟨c,_,eq⟩ := scales x i t
    let _ : Nonempty ((S x).D i) := Fintype.card_pos_iff.mp (by
      rw [← ((S x).fits i).card]
      exact Fintype.card_pos)
    have live := ((S x).fits i).nonzero t
    have hit := packet_index_iff ((S x).Q i) (A x i) (orth x i) (fixed x i)
      live eq (selected x i)
    change _ ↔ j = Fintype.equivFin (LineCoordinates (S x) i) (z i)
    unfold candidate
    rw [hit,names x z decoded i]
    constructor
    · intro equal
      have same : t = z i := (matching x i).injective equal.symm
      exact ((Fintype.equivFin (LineCoordinates (S x) i)).apply_symm_apply j).symm.trans
        (congrArg (Fintype.equivFin (LineCoordinates (S x) i)) same)
    · intro equal
      apply congrArg (matching x i)
      exact ((Fintype.equivFin (LineCoordinates (S x) i)).injective (by
        simpa only [t,Equiv.apply_symm_apply] using equal.symm))

end Holant.Quadratic.Mixed.WeylNetwork.Setup.Tables
