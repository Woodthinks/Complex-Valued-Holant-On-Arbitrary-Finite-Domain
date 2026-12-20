import Holant.MachineRegisteredDecoderSearch
import Holant.ResidueTerminalLineAlphabet

/-! A solver wire reads the packet at its original physical wire-slot
address, and the chosen finite-field extension supplies its entries. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Chart.Weyl
  Quadratic.Mixed Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)]
  {e : Oracle.Index K} {f : Oracle.Index L} {a w d : ℕ}
  {Gx : ∀ x,PhysicalLayout (S x) a}
  (P : HeadPacketReads enc e Gx w) (layout : Reads enc Gx)
  (extension : Extension.Indexed enc e f) (setup : ∀ x,Setup d (L x))
  (place : ∀ x,Fin (setup x).n → Fin (Gx x).regBook.entries.length)
  (carrier : ∀ x i,(setup x).D i ≃ Fin ((Gx x).regDegree (place x i)))
  (selected : ∀ x i,Fin (P.count x ((Gx x).registeredPlace (place x i))))
  (slot : ∀ x i,(setup x).I i)

include layout extension in
theorem setup_packet_read
    (placementRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (setup (r y)).n),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Counts code (fun y => (place (r y) (i y)).val))
    (selectedRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (setup (r y)).n),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Counts code (fun y => (selected (r y) (i y)).val))
    (carrierRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (setup (r y)).n)
      (v : ∀ y,(setup (r y)).D (i y)), Computes code (fun y => enc (r y)) →
      Counts code (fun y => (i y).val) → Counts code (fun y => (Fintype.equivFin _ (v y)).val) →
      Counts code (fun y => (Fintype.equivFin _ (carrier (r y) (i y) (v y))).val))
    (comparison : ∀ x i,
      (setup x).Q i (slot x i) =
        ((P.line x (place x i) (selected x i)).map (algebraMap (K x) (L x))).submatrix
          ((carrier x i).prodCongr (carrier x i)) ((carrier x i).prodCongr (carrier x i))) :
    ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (setup (r y)).n)
      (u v s t : ∀ y,(setup (r y)).D (i y)),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Counts code (fun y => (Fintype.equivFin _ (u y)).val) →
      Counts code (fun y => (Fintype.equivFin _ (v y)).val) →
      Counts code (fun y => (Fintype.equivFin _ (s y)).val) →
      Counts code (fun y => (Fintype.equivFin _ (t y)).val) →
      (f.pull r).Val code (fun y => (setup (r y)).Q (i y) (slot (r y) (i y))
        (u y,v y) (s y,t y)) := by
  intro Y code r i u v s t hr hi hu hv hs ht
  have convert := carrierRead (code := code) r i
  have result := P.line_entry_extension layout extension r (fun y => place (r y) (i y))
    (fun y => selected (r y) (i y))
    (fun y => carrier (r y) (i y) (u y)) (fun y => carrier (r y) (i y) (v y))
    (fun y => carrier (r y) (i y) (s y)) (fun y => carrier (r y) (i y) (t y))
    hr (placementRead r i hr hi) (selectedRead r i hr hi)
    (convert u hr hi hu) (convert v hr hi hv) (convert s hr hi hs) (convert t hr hi ht)
  exact result.cong fun y => by rw [comparison]; rfl

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Oracle Oracle.Book
open scoped Classical

variable {D : Type} {d : Data D} {a : ℕ} (G : PhysicalLayout d a)

def registeredPlaceEmbedding : Fin G.regBook.entries.length ↪ d.C × Fin a :=
  (G.regBook.order.symm.toEmbedding.trans
    (⟨Subtype.val,Subtype.val_injective⟩ : G.Reg ↪ Fin (d.formalSize a))).trans
      (formalPlaceEquiv d a).toEmbedding

theorem registeredPlaceEmbedding_apply (i : Fin G.regBook.entries.length) :
    G.registeredPlaceEmbedding i = G.registeredPlace i := rfl

theorem registeredPlaceEmbedding_range (k : d.C × Fin a) :
    k ∈ Set.range G.registeredPlaceEmbedding ↔ G.retained ((formalPlaceEquiv d a).symm k) := by
  constructor
  · rintro ⟨i,h⟩
    have e : (G.regBook.order.symm i).val = (formalPlaceEquiv d a).symm k := by
      apply (formalPlaceEquiv d a).injective
      rw [Equiv.apply_symm_apply]
      exact h
    rw [← e]
    exact (G.regBook.order.symm i).property
  · intro h
    let i := G.regBook.order ⟨(formalPlaceEquiv d a).symm k,h⟩
    refine ⟨i,?_⟩
    change formalPlaceEquiv d a (G.regBook.order.symm i).val = k
    simp [i]

variable {X : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {H : ∀ x,PhysicalLayout (S x) a} (reads : Reads enc H)

include reads in
theorem Reads.registeredPlace_test {Y : Type} {code : Y → Word} (r : Y → X)
    (k : ∀ y,(S (r y)).C × Fin a) (hr : Computes code (fun y => enc (r y)))
    (hk : Read code (fun y => (S (r y)).wires.prod (Book.fin a)) k) :
    Tests code (fun y => k y ∈ Set.range (H (r y)).registeredPlaceEmbedding) := by
  let ordinal (y : Y) := (formalPlaceEquiv (S (r y)) a).symm (k y)
  have first := Book.listed (reads.input.wires.read r hr) (Book.left hk)
  have last := (Book.right hk).finite
  have readIndex : Counts code (fun y => (ordinal y).val) := by
    apply ((first.mul (.const _ a)).add last).cong
    intro y
    change _ = (k y).2.val + a * ((S (r y)).wires.order (k y).1).val
    rw [Nat.add_comm,Nat.mul_comm]
  exact (reads.retained r ordinal hr readIndex).iff fun y =>
    ((H (r y)).registeredPlaceEmbedding_range (k y)).symm

/-- A register with the same number of wires uses exactly the retained
physical slots, preserving the compact numerical wire index. -/
def registeredPlaceCast {n : ℕ} (same : n = G.regBook.entries.length) : Fin n ↪ d.C × Fin a :=
  (finCongr same).toEmbedding.trans G.registeredPlaceEmbedding

omit [Fintype D] in
theorem registeredPlaceCast_range {n : ℕ} (same : n = G.regBook.entries.length)
    (k : d.C × Fin a) :
    k ∈ Set.range (G.registeredPlaceCast same) ↔ k ∈ Set.range G.registeredPlaceEmbedding := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨finCongr same i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨(finCongr same).symm i,by simpa [registeredPlaceCast] using hi⟩

include reads in
theorem Reads.registeredPlaceCast_read {n : X → ℕ}
    (same : ∀ x,n x = (H x).regBook.entries.length)
    {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (n (r y)))
    (hr : Computes code (fun y => enc (r y))) (hi : Counts code (fun y => (i y).val)) :
    Read code (fun y => (S (r y)).wires.prod (Book.fin a))
      (fun y => (H (r y)).registeredPlaceCast (same (r y)) (i y)) := by
  have number : Counts code (fun y => (finCongr (same (r y)) (i y)).val) := by
    simpa using hi
  exact reads.registeredPlaceRead r _ hr number

include reads in
theorem Reads.registeredPlaceCast_test {n : X → ℕ}
    (same : ∀ x,n x = (H x).regBook.entries.length)
    {Y : Type} {code : Y → Word} (r : Y → X) (k : ∀ y,(S (r y)).C × Fin a)
    (hr : Computes code (fun y => enc (r y)))
    (hk : Read code (fun y => (S (r y)).wires.prod (Book.fin a)) k) :
    Tests code (fun y => k y ∈ Set.range ((H (r y)).registeredPlaceCast (same (r y)))) :=
  (reads.registeredPlace_test r k hr hk).iff fun y =>
    ((H (r y)).registeredPlaceCast_range (same (r y)) (k y)).symm

end Holant.Channel.Filtration.Data.PhysicalLayout

namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open Oracle Oracle.Book
open scoped Classical

variable {X : Type} {enc : X → Word} {K J : X → Type} [∀ x,Field (K x)]
  [∀ x,DecidableEq (J x)] {A : ∀ x,J x → Type}
  {R : ∀ x,Register (K x)} {T : ∀ x,Fin (R x).n → Type} {d b : ℕ}
  (book : ∀ x,Book (J x)) (place : ∀ x,Fin (R x).n ↪ J x)
  (matching : ∀ x i,(R x).G i × (R x).B i ≃ T x i)
  (code : ∀ x i,T x i ↪ A x (place x i)) (default : ∀ x j,A x j)
  (hd : ∀ x i,Fintype.card ((R x).G i) ≤ d)
  (hb : ∀ x v,Fintype.card (State (R x).p (R x).G v) ≤ b)
  (row : ∀ x j,A x j)

omit [(x : X) → DecidableEq (J x)] in
theorem physicalNaming_active_read (names : Listable enc book)
    (wires : Counts enc (fun x => (R x).n))
    (outside : ∀ {Y : Type} {src : Y → Word} (r : Y → X) (j : ∀ y,J (r y)),
      Computes src (fun y => enc (r y)) → Read src (fun y => book (r y)) j →
      Tests src (fun y => j y ∉ Set.range (place (r y)) → row (r y) (j y) = default (r y) (j y)))
    (inside : ∀ {Y : Type} {src : Y → Word} (r : Y → X) (i : ∀ y,Fin (R (r y)).n),
      Computes src (fun y => enc (r y)) → Counts src (fun y => (i y).val) →
      Tests src (fun y => ∃ z,row (r y) (place (r y) (i y)) = code (r y) (i y) z)) :
    Tests enc (fun x => (((R x).physicalNaming (place x)
      (fun i => (matching x i).toEmbedding.trans (code x i)) (default x) (hd x) (hb x)).decode (row x)).isSome = true) := by
  have allOutside := Book.all names (f := fun x j => j ∉ Set.range (place x) →
    row x j = default x j) outside
  have allInside := Book.all (Book.list_fin wires) (f := fun x i =>
    ∃ z,row x (place x i) = code x i z) (fun r i hr hi => inside r i hr hi.finite)
  exact (allOutside.and allInside).iff fun x =>
    ((R x).physicalNaming_active_packets (place x) (matching x) (code x)
      (default x) (hd x) (hb x) (row x)).symm

end Holant.Quadratic.Mixed.WeylNetwork.Register
