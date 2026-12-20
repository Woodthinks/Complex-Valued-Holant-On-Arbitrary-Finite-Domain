import Holant.MachineRegisteredPacketAccess

/-! Concrete agreement between a physical row and the packet index used by
the register decoder. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data.TerminalLineAlphabet
open Matrix Oracle Oracle.Book Oracle.Routing ClassicalSum
  Quadratic.Mixed Quadratic.Mixed.WeylNetwork
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {X D L : Type} [Fintype D] [Field L] {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] {d a l w b u : ℕ}
  (P : ∀ q : HeadRequest S,Fin d → Matrix D D (K q.1))
  (lineCount : ∀ x,(S x).C → Fin a → Fin d → ℕ)
  (bound : d ≤ u) (width : max 1 (d*l) ≤ w)
  (q : TerminalAlphabet.Queries P bound) (R : Register L)
  (place : Fin R.n ↪ (S q.1).C × Fin a)
  (small : ∀ i,lineCount q.1 (place i).1 (place i).2
    (TerminalAlphabet.chosen P bound q (place i).1) ≤ l)
  (positive : ∀ i,0 < lineCount q.1 (place i).1 (place i).2
    (TerminalAlphabet.chosen P bound q (place i).1))
  (matching : ∀ i,R.G i × R.B i ≃ Fin (lineCount q.1 (place i).1 (place i).2
    (TerminalAlphabet.chosen P bound q (place i).1)))
  (default : ClassicalSum.Tuple (Routing.Alphabet w) (sort (l := l) P lineCount width q.1).sort)
  (hd : ∀ i,Fintype.card (R.G i) ≤ d)
  (hb : ∀ v,Fintype.card (Quadratic.Mixed.State R.p R.G v) ≤ b)

theorem selectedPacketTotal_names
    (row : ClassicalSum.Tuple (Routing.Alphabet w) (sort (l := l) P lineCount width q.1).sort)
    (z : Quadratic.Mixed.Label R.G R.B)
    (decoded : (R.physicalNaming place
      (fun i => (matching i).toEmbedding.trans
        (selectedPacketCode P lineCount bound q (place i) (small i)))
      default hd hb).decode row = some z) :
    ∀ i,selectedPacketTotal P lineCount bound q (place i) (row (place i)) (positive i) = matching i (z i) := by
  let letter := fun i => (matching i).toEmbedding.trans
    (selectedPacketCode P lineCount bound q (place i) (small i))
  let N := R.physicalNaming place letter default hd hb
  have eq : row = N.encode z := (N.inverse row z).mp decoded
  intro i
  rw [eq]
  unfold N
  rw [R.physicalNaming_at place letter default hd hb z i]
  exact selectedPacketTotal_code P lineCount bound q (place i) (small i) (positive i) (matching i (z i))

end Holant.Channel.Filtration.Data.TerminalLineAlphabet

namespace Holant.Channel.Filtration.Data.TerminalLineAlphabet
open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Routing ClassicalSum
  Quadratic.Mixed Quadratic.Mixed.WeylNetwork
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {X D Y : Type} [Fintype D] {enc : X → Word} {code : Y → Word}
  {S : X → Data D} {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)]
  {e : Oracle.Index K} {d a l w b u : ℕ} [NeZero d] [NeZero l]
  (P : ∀ q : HeadRequest S,Fin d → Matrix D D (K q.1))
  (lineCount : ∀ x,(S x).C → Fin a → Fin d → ℕ)
  (data : InputData enc S) (ops : e.RingOps false (fun _ => True) enc)
  (pRead : ∀ i,MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun q => P q i))
  (countRead : ∀ {Z : Type} {src : Z → Word} (r : Z → X) (k : ∀ z,(S (r z)).C × Fin a),
    Computes src (fun z => enc (r z)) → Read src (fun z => registerBook (S := S) (a := a) (r z)) k →
    ∀ i,Counts src (fun z => lineCount (r z) (k z).1 (k z).2 i))
  (bound : d ≤ u) (width : max 1 (d*l) ≤ w)
  (positive : ∀ q : TerminalAlphabet.Queries P bound,∀ k : (S q.1).C × Fin a,
    0 < lineCount q.1 k.1 k.2 (TerminalAlphabet.chosen P bound q k.1))
  (q : Y → TerminalAlphabet.Queries P bound)
  (queryRead : Computes code (fun y => TerminalAlphabet.choiceCode (enc := enc) P bound (q y)))
  (R : ∀ y,Register (L (q y).1))
  (place : ∀ y,Fin (R y).n ↪ (S (q y).1).C × Fin a)
  (small : ∀ y i,lineCount (q y).1 (place y i).1 (place y i).2
    (TerminalAlphabet.chosen P bound (q y) (place y i).1) ≤ l)
  (matching : ∀ y i,(R y).G i × (R y).B i ≃ Fin (lineCount (q y).1 (place y i).1 (place y i).2
    (TerminalAlphabet.chosen P bound (q y) (place y i).1)))
  (hd : ∀ y i,Fintype.card ((R y).G i) ≤ d)
  (hb : ∀ y v,Fintype.card (Quadratic.Mixed.State (R y).p (R y).G v) ≤ b)
  (row : ∀ y,ClassicalSum.Tuple (Routing.Alphabet w) (sort (l := l) P lineCount width (q y).1).sort)

include data ops pRead countRead queryRead in
omit [NeZero d] in
/-- The sector-aware identity row and physical packet memberships decide
whether the whole physical word decodes as a register label. -/
theorem physicalNaming_active_physical
    (rowRead : Tape code (fun y => (sort (l := l) P lineCount width (q y).1).schema.row) row)
    (names : Listable code (fun y => registerBook (S := S) (a := a) (q y).1))
    (wires : Counts code (fun y => (R y).n))
    (placeRead : ∀ {Z : Type} {src : Z → Word} (r : Z → Y) (i : ∀ z,Fin (R (r z)).n),
      Computes src (fun z => code (r z)) → Counts src (fun z => (i z).val) →
      Read src (fun z => registerBook (S := S) (a := a) (q (r z)).1)
        (fun z => place (r z) (i z)))
    (placeTest : ∀ {Z : Type} {src : Z → Word} (r : Z → Y) (k : ∀ z,(S (q (r z)).1).C × Fin a),
      Computes src (fun z => code (r z)) →
      Read src (fun z => registerBook (S := S) (a := a) (q (r z)).1) k →
      Tests src (fun z => k z ∈ Set.range (place (r z)))) :
    Tests code (fun y => (((R y).physicalNaming (place y)
      (fun i => (matching y i).toEmbedding.trans
        (selectedPacketCode P lineCount bound (q y) (place y i) (small y i)))
      (queryIdentityDefault P lineCount bound width positive (q y)) (hd y) (hb y)).decode (row y)).isSome = true) := by
  apply Register.physicalNaming_active_read (fun y => registerBook (S := S) (a := a) (q y).1)
    place matching (fun y i => selectedPacketCode P lineCount bound (q y) (place y i) (small y i))
    (fun y => queryIdentityDefault P lineCount bound width positive (q y)) hd hb row names wires
  · intro Z src r k hr hk
    have cat := (catalog (l := l) P lineCount data ops pRead countRead width).read
      (fun z => (q (r z)).1) ((queryRead.read r hr).fst)
    have actual := cat.cell (rowRead.read r hr) hk
    have default := cat.cell ((read_queryIdentityDefault P lineCount data ops pRead countRead
      bound width positive).read (q ∘ r) (queryRead.read r hr)) hk
    exact ((placeTest r k hr hk).not).imp
      (actual.eq default (fun _ => Tape.number_unique))
  · intro Z src r i hr hi
    have p := placeRead r i hr hi
    have cat := (catalog (l := l) P lineCount data ops pRead countRead width).read
      (fun z => (q (r z)).1) ((queryRead.read r hr).fst)
    have actual := cat.cell (rowRead.read r hr) p
    have test := test_packet_valid P lineCount data ops pRead countRead bound
      (q ∘ r) (fun z => place (r z) (i z)) (fun z => row (r z) (place (r z) (i z)))
      (queryRead.read r hr) p actual.finite
    apply test.iff
    intro z
    simp only [Function.comp_apply]
    refine (selectedPacketCode_range P lineCount bound (q (r z))
      (place (r z) (i z)) (small (r z) (i z)) (row (r z) (place (r z) (i z)))).trans ?_
    constructor <;> rintro ⟨v,h⟩ <;> exact ⟨v,h.symm⟩

include data ops pRead countRead queryRead in
omit [NeZero d] in
theorem physicalNaming_active_layout
    (layout : ∀ y,PhysicalLayout (S (q y).1) a)
    (reads : PhysicalLayout.Reads code layout)
    (same : ∀ y,(R y).n = (layout y).regBook.entries.length)
    (smallLayout : ∀ y i,lineCount (q y).1
      ((layout y).registeredPlaceCast (same y) i).1 ((layout y).registeredPlaceCast (same y) i).2
      (TerminalAlphabet.chosen P bound (q y) ((layout y).registeredPlaceCast (same y) i).1) ≤ l)
    (matchingLayout : ∀ y i,(R y).G i × (R y).B i ≃ Fin (lineCount (q y).1
      ((layout y).registeredPlaceCast (same y) i).1 ((layout y).registeredPlaceCast (same y) i).2
      (TerminalAlphabet.chosen P bound (q y) ((layout y).registeredPlaceCast (same y) i).1)))
    (rowRead : Tape code (fun y => (sort (l := l) P lineCount width (q y).1).schema.row) row) :
    Tests code (fun y => (((R y).physicalNaming ((layout y).registeredPlaceCast (same y))
      (fun i => (matchingLayout y i).toEmbedding.trans
        (selectedPacketCode P lineCount bound (q y) ((layout y).registeredPlaceCast (same y) i)
          (smallLayout y i))) (queryIdentityDefault P lineCount bound width positive (q y))
      (hd y) (hb y)).decode (row y)).isSome = true) := by
  have allNames : Listable code (fun y => registerBook (S := S) (a := a) (q y).1) :=
    Book.list_prod (data.wires.read (fun y => (q y).1) queryRead.fst) (Book.list_fin (.const _ a))
  have wireCount : Counts code (fun y => (R y).n) :=
    reads.registers.count.cong (fun y => (same y).symm)
  exact physicalNaming_active_physical P lineCount data ops pRead countRead bound width positive
    q queryRead R (fun y => (layout y).registeredPlaceCast (same y)) smallLayout matchingLayout
    hd hb row rowRead allNames wireCount
    (fun r i hr hi => reads.registeredPlaceCast_read same r i hr hi)
    (fun r k hr hk => reads.registeredPlaceCast_test same r k hr hk)

end Holant.Channel.Filtration.Data.TerminalLineAlphabet
