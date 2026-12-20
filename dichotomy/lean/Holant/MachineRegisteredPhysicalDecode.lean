import Holant.MachineRegisteredPhysicalNames

/-! Assemble the executable register decoder using the physical terminal
alphabet and the packet projectors in the generated frame. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data.TerminalLineAlphabet
open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Chart.Weyl Oracle.Routing ClassicalSum
  Quadratic.Mixed Quadratic.Mixed.WeylNetwork
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {X D Y : Type} [Fintype D] {enc : X → Word} {code : Y → Word}
  {S : X → Data D} {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)]
  {e : Oracle.Index K} {f : Oracle.Index L} {d a l w b u : ℕ} [NeZero d] [NeZero l]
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
  (setup : ∀ y,Setup d (L (q y).1))
  (layout : ∀ y,PhysicalLayout (S (q y).1) a)
  (reads : PhysicalLayout.Reads code layout)
  (same : ∀ y,(setup y).register.n = (layout y).regBook.entries.length)
  (small : ∀ y i,lineCount (q y).1
    ((layout y).registeredPlaceCast (same y) i).1 ((layout y).registeredPlaceCast (same y) i).2
    (TerminalAlphabet.chosen P bound (q y) ((layout y).registeredPlaceCast (same y) i).1) ≤ l)
  (matching : ∀ y i,(setup y).register.G i × (setup y).register.B i ≃ Fin (lineCount (q y).1
    ((layout y).registeredPlaceCast (same y) i).1 ((layout y).registeredPlaceCast (same y) i).2
    (TerminalAlphabet.chosen P bound (q y) ((layout y).registeredPlaceCast (same y) i).1)))
  (hd : ∀ y i,Fintype.card ((setup y).register.G i) ≤ d)
  (hb : ∀ y v,Fintype.card (Quadratic.Mixed.State (setup y).register.p (setup y).register.G v) ≤ b)
  (row : ∀ y,ClassicalSum.Tuple (Routing.Alphabet w) (sort (l := l) P lineCount width (q y).1).sort)

def physicalRowNaming (y : Y) : (setup y).register.Naming
    (ClassicalSum.Tuple (Routing.Alphabet w) (sort (l := l) P lineCount width (q y).1).sort) d b :=
  (setup y).register.physicalNaming ((layout y).registeredPlaceCast (same y))
    (fun i => (matching y i).toEmbedding.trans
      (selectedPacketCode P lineCount bound (q y) ((layout y).registeredPlaceCast (same y) i) (small y i)))
    (queryIdentityDefault P lineCount bound width positive (q y)) (hd y) (hb y)

def physicalRowSelected (y : Y) (i : Fin (setup y).n) : Fin (lineCount (q y).1
    ((layout y).registeredPlaceCast (same y) i).1 ((layout y).registeredPlaceCast (same y) i).2
    (TerminalAlphabet.chosen P bound (q y) ((layout y).registeredPlaceCast (same y) i).1)) :=
  selectedPacketTotal P lineCount bound (q y) ((layout y).registeredPlaceCast (same y) i)
    (row y ((layout y).registeredPlaceCast (same y) i))
    (positive (q y) ((layout y).registeredPlaceCast (same y) i))

include data ops pRead countRead queryRead reads in
omit [NeZero d] [NeZero l] in
theorem physicalRowSelected_read
    (rowRead : Tape code (fun y => (sort (l := l) P lineCount width (q y).1).schema.row) row)
    {Z : Type} {src : Z → Word} (r : Z → Y) (i : ∀ z,Fin (setup (r z)).n)
    (hr : Computes src (fun z => code (r z))) (hi : Counts src (fun z => (i z).val)) :
    Counts src (fun z => (physicalRowSelected P lineCount bound width positive q setup layout same row (r z) (i z)).val) := by
  have place := reads.registeredPlaceCast_read same r i hr hi
  exact read_selectedPacketTotalAtRow P lineCount data ops pRead countRead bound width
    (q ∘ r) (fun z => (layout (r z)).registeredPlaceCast (same (r z)) (i z))
    (fun z => row (r z)) (queryRead.read r hr) place (rowRead.read r hr)
    (fun z => positive (q (r z)) ((layout (r z)).registeredPlaceCast (same (r z)) (i z)))

include data ops pRead countRead queryRead reads in
omit [NeZero d] in
theorem physicalRow_decode
    (tables : Setup.Tables code (f.pull (fun y => (q y).1)) setup)
    (fieldOps : (f.pull (fun y => (q y).1)).RingOps false (fun _ => True) code)
    (rowRead : Tape code (fun y => (sort (l := l) P lineCount width (q y).1).schema.row) row)
    (slot : ∀ y i,Fin (lineCount (q y).1
      ((layout y).registeredPlaceCast (same y) i).1 ((layout y).registeredPlaceCast (same y) i).2
      (TerminalAlphabet.chosen P bound (q y) ((layout y).registeredPlaceCast (same y) i).1)) ≃ (setup y).I i)
    (readQ : ∀ {Z : Type} {src : Z → Word} (r : Z → Y) (i : ∀ z,Fin (setup (r z)).n)
      (u v s t : ∀ z,(setup (r z)).D (i z)), Computes src (fun z => code (r z)) →
      Counts src (fun z => (i z).val) →
      Counts src (fun z => (Fintype.equivFin _ (u z)).val) →
      Counts src (fun z => (Fintype.equivFin _ (v z)).val) →
      Counts src (fun z => (Fintype.equivFin _ (s z)).val) →
      Counts src (fun z => (Fintype.equivFin _ (t z)).val) →
      (f.pull (fun z => (q (r z)).1)).Val src
        (fun z => (setup (r z)).Q (i z)
          (slot (r z) (i z) (physicalRowSelected P lineCount bound width positive q setup layout same row (r z) (i z)))
          (u z,v z) (s z,t z)))
    (A : ∀ y (i : Fin (setup y).n),(setup y).I i → Matrix ((setup y).D i) ((setup y).D i) (L (q y).1))
    (orth : ∀ y i j k,j ≠ k → (setup y).Q i j * (setup y).Q i k = 0)
    (fixed : ∀ y i j,(setup y).Q i j *ᵥ flat (A y i j) = flat (A y i j))
    (scales : ∀ y i z,∃ c : L (q y).1,c ≠ 0 ∧
      op ((setup y).table i).P ((setup y).table i).U ((setup y).table i).V z =
        c • A y i (slot y i (matching y i z))) :
    Register.Decode code (f.pull (fun y => (q y).1)) (fun y => (setup y).register)
      (fun y => (setup y).letters)
      (physicalRowNaming P lineCount bound width positive q setup layout same small matching hd hb) row := by
  have active := physicalNaming_active_layout P lineCount data ops pRead countRead bound width positive
    q queryRead (fun y => (setup y).register) hd hb row layout reads same small matching rowRead
  apply tables.decode_of_physical_packets fieldOps
    (fun y i => slot y i (physicalRowSelected P lineCount bound width positive q setup layout same row y i))
    active readQ A (fun y i => (matching y i).trans (slot y i)) orth fixed scales
  intro y z decoded i
  apply congrArg (slot y i)
  exact selectedPacketTotal_names P lineCount bound width (q y) (setup y).register
    ((layout y).registeredPlaceCast (same y)) (small y)
    (fun i => positive (q y) ((layout y).registeredPlaceCast (same y) i))
    (matching y) _ (hd y) (hb y) (row y) z decoded i

end Holant.Channel.Filtration.Data.TerminalLineAlphabet
