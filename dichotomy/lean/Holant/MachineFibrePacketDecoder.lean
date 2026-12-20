import Holant.MachineFibrePacketProduction
import Holant.MachineFibrePhysicalAnswer
import Holant.MachineRegisteredPhysicalDecode

/-! Compile the names of the selected chart into the original physical
line slots. The decoder reads a single projector of the actual packet
rather than enumerating a whole register assignment. -/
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

def packetNumber (y : Y) (i : Fin (F y).A.n) : Fin (lineCount (q y).1
    ((layout y).registeredPlace i).1 ((layout y).registeredPlace i).2
    (TerminalAlphabet.chosen P bound (q y) ((layout y).registeredPlace i).1)) ≃ (F y).A.I i :=
  finCongr (ordered y i).symm

def lineMatching (y : Y) (i : Fin (F y).A.n) :
    (F y).A.register.G i × (F y).A.register.B i ≃ Fin (lineCount (q y).1
      ((layout y).registeredPlace i).1 ((layout y).registeredPlace i).2
      (TerminalAlphabet.chosen P bound (q y) ((layout y).registeredPlace i).1)) :=
  ((names y).matching i).trans (packetNumber P lineCount bound q layout packet ordered F y i).symm

theorem lineViewBound (y : Y) (v : Fin (F y).A.register.v) :
    Fintype.card (Quadratic.Mixed.State (F y).A.register.p (F y).A.register.G v) ≤ d ^ m :=
  ((F y).A.bound v).trans (Nat.pow_le_pow_right (NeZero.pos d) ((F y).valid.short v))

def packetNaming (y : Y) : (F y).A.register.Naming
    (ClassicalSum.Tuple (Routing.Alphabet w) (sort (l := l) P lineCount width (q y).1).sort) d (d ^ m) :=
  physicalRowNaming P lineCount bound width positive q (fun y => (F y).A) layout (fun _ => rfl)
    (fun _ _ => small _ _ _ _) (lineMatching P lineCount bound q layout packet ordered F names)
    (fun y => (F y).A.small) (lineViewBound P bound q layout packet F) y

variable (data : InputData enc S) (ops : e.RingOps false (fun _ => True) enc)
  (pRead : ∀ i,MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun q => P q i))
  (countRead : ∀ {Z : Type} {src : Z → Word} (r : Z → X) (k : ∀ z,(S (r z)).C × Fin a),
    Computes src (fun z => enc (r z)) → Read src (fun z => registerBook (S := S) (a := a) (r z)) k →
    ∀ i,Counts src (fun z => lineCount (r z) (k z).1 (k z).2 i))
  (queryRead : Computes code (fun y => TerminalAlphabet.choiceCode (enc := enc) P bound (q y)))
  (reads : PhysicalLayout.Reads code layout)
  (extension : Extension.Indexed enc e f)
  (generated : Fibre.Generated code (f.pull (fun y => (q y).1)) F)

include data ops pRead countRead queryRead reads extension generated in
theorem packet_decode {Z : Type} {src : Z → Word} (t : Z → Y)
    (row : ∀ z,ClassicalSum.Tuple (Routing.Alphabet w) (sort (l := l) P lineCount width (q (t z)).1).sort)
    (ht : Computes src (fun z => code (t z)))
    (rowRead : Tape src (fun z => (sort (l := l) P lineCount width (q (t z)).1).schema.row) row) :
    Register.Decode src (f.pull (fun z => (q (t z)).1)) (fun z => (F (t z)).A.register)
      (fun z => (F (t z)).A.letters)
      (fun z => packetNaming P lineCount bound width positive small q layout packet ordered F names (t z))
      row := by
  have base : Computes code (fun y => enc (q y).1) :=
    (.first _ _ : Computes (TerminalAlphabet.choiceCode (enc := enc) P bound) (fun q => enc q.1)).read q queryRead
  let T := fun z => (F (t z)).A
  let G := fun z => layout (t z)
  let same : ∀ z,(T z).register.n = (G z).regBook.entries.length := fun _ => rfl
  let slot := fun z => packetNumber P lineCount bound q layout packet ordered F (t z)
  let matchLine := fun z => lineMatching P lineCount bound q layout packet ordered F names (t z)
  let selected := physicalRowSelected P lineCount bound width positive (q ∘ t) T G same row
  let A := fun z (i : Fin (T z).n) (j : (T z).I i) =>
    op ((T z).table i).P ((T z).table i).U ((T z).table i).V (((names (t z)).matching i).symm j)
  refine physicalRow_decode P lineCount data ops pRead countRead bound width positive (q ∘ t)
    (queryRead.read t ht) T G (reads.read t ht) same (fun _ _ => small _ _ _ _) matchLine
    (fun z => (T z).small) (fun z => lineViewBound P bound q layout packet F (t z))
    row (generated.frame.tables.read t ht) (extension.field.read (fun z => (q (t z)).1)
      (base.read t ht)) rowRead slot ?_ A ?_ ?_ ?_
  · intro U input r i u v s h hr hi hu hv hs hh
    have number := physicalRowSelected_read P lineCount data ops pRead countRead bound width positive
      (q ∘ t) (queryRead.read t ht) T G (reads.read t ht) same row rowRead r i hr hi
    exact packet.line_entry_extension reads (extension.read (fun y => (q y).1) base) (t ∘ r) i
      (fun y => Fin.cast (ordered (t (r y)) (i y)).symm (selected (r y) (i y)))
      u v s h (ht.read r hr) hi number hu hv hs hh
  · exact fun z i => ((F (t z)).packet_cut i).orth
  · intro z i j
    have fixed := (names (t z)).fixed i (((names (t z)).matching i).symm j)
    rw [Equiv.apply_symm_apply] at fixed
    exact fixed
  · intro z i u
    refine ⟨1,one_ne_zero,?_⟩
    rw [one_smul]
    have same : (slot z i) (matchLine z i u) = (names (t z)).matching i u :=
      (slot z i).apply_symm_apply ((names (t z)).matching i u)
    change _ = op ((T z).table i).P ((T z).table i).U ((T z).table i).V
      (((names (t z)).matching i).symm (slot z i (matchLine z i u)))
    rw [same]
    exact congrArg (op ((T z).table i).P ((T z).table i).U ((T z).table i).V)
      (((names (t z)).matching i).symm_apply_apply u).symm

end Holant.Channel.Filtration.Data.TerminalLineAlphabet
