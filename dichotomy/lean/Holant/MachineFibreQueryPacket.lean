import Holant.MachineFibrePointPacket
import Holant.MachineFibrePhysicalPackets

/-! A registered slot queries its head, slot number and selected sector
on the same tape. Reading a compressed packet requires no enumeration
of the other register entries. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := L) (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {w : ℕ} (bound : (Fintype.card D) ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
    (l.pull Sigma.fst) heads.P heads.guardedSlot)
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩
open Channel.Filtration.Data
local notation "Q" => TerminalAlphabet.Queries heads.P bound
local notation "request" => TerminalAlphabet.choiceCode (enc := enc) heads.P bound
local notation "chosen" => (TerminalAlphabet.chosen heads.P bound)
local notation "live" => (TerminalAlphabet.chosen_live heads.P bound)
variable {Y : Type} {code : Y → Oracle.Word}

def queryLineCount (q : Q) (k : (S q.1).C × Fin d) : ℕ :=
  heads.pointCount q.1 k.1 k.2 (chosen q k.1)

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem querySector_read (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    (r : Y → Q) (a : ∀ y,(S (r y).1).C)
    (hr : Computes code (fun y => request (r y)))
    (ha : Read code (fun y => (S (r y).1).wires) a) :
    Tests code (fun y => chosen (r y) (a y)) := by
  have raw := TerminalAlphabet.read_chosen heads.P bound data ops heads.pRead r a hr ha
  exact Known.finite (fun j => raw.eq (Builds.const _ (Tape.number j)) (fun _ => Tape.number_unique))

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem queryLineCount_read (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    (countRead : ∀ {Z : Type} {src : Z → Word} (t : Z → X) (pos : ∀ z,(S (t z)).C × Fin d),
      Computes src (fun z => enc (t z)) →
      Read src (fun z => TerminalLineAlphabet.registerBook («S» := S) (a := d) (t z)) pos →
      ∀ i,Counts src (fun z => heads.pointCount (t z) (pos z).1 (pos z).2 i))
    (r : Y → Q) (k : ∀ y,(S (r y).1).C × Fin d)
    (hr : Computes code (fun y => request (r y)))
    (hk : Read code (fun y => (S (r y).1).wires.prod (Book.fin d)) k) :
    Counts code (fun y => heads.queryLineCount bound (r y) (k y)) := by
  have origin : Computes code (fun y => enc (r y).1) :=
    (Builds.first _ _ : Computes request (fun q : Q => enc q.1)).read r hr
  have test := heads.querySector_read bound data ops r (fun y => (k y).1) hr (Book.left hk)
  apply test.casesOn
  intro j
  have count := countRead (fun y => (r y).1) k origin hk j
  refine (count.read (fun z : {y // chosen (r y) (k y).1 = j} => z.val) (.identity _)).cong ?_
  rintro ⟨y,rfl⟩
  rfl

def QueryWidth (q : Q) (layout : PhysicalLayout (S q.1) d) : Prop :=
  ∀ i,
    let k := layout.registeredPlace i
    layout.regDegree i = max 1
      (joint.selectedShape ⟨q.1,k.1⟩ (chosen q k.1) (live q k.1) k.2).val

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem queryWidth_bound (q : Q) (layout : PhysicalLayout (S q.1) d)
    (size : heads.QueryWidth bound joint q layout) (i : Fin layout.regBook.entries.length) :
    layout.regDegree i ≤ d := by
  rw [size i]
  exact max_le Fintype.card_pos (Nat.le_of_lt_succ (Fin.isLt _))

def queryPackets (panel : heads.PointPanel)
    (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    (countRead : ∀ {Z : Type} {src : Z → Word} (t : Z → X) (pos : ∀ z,(S (t z)).C × Fin d),
      Computes src (fun z => enc (t z)) →
      Read src (fun z => TerminalLineAlphabet.registerBook («S» := S) (a := d) (t z)) pos →
      ∀ i,Counts src (fun z => heads.pointCount (t z) (pos z).1 (pos z).2 i))
    (r : Y → Q) (hr : Computes code (fun y => request (r y)))
    (layout : ∀ y,PhysicalLayout (S (r y).1) d)
    (size : ∀ y,heads.QueryWidth bound joint (r y) (layout y)) :
    PhysicalLayout.HeadPacketReads («S» := fun y => S (r y).1) code
      (l.pull (fun y => (r y).1)) layout d where
  count y := heads.queryLineCount bound (r y)
  width y := heads.queryWidth_bound bound joint (r y) (layout y) (size y)
  line y i :=
    let k := (layout y).registeredPlace i
    heads.pointPacketLine joint panel ⟨(r y).1,k.1⟩ k.2
      ⟨chosen (r y) k.1,live (r y) k.1⟩ (size y i)
  readCount a k ha hk := heads.queryLineCount_read bound data ops countRead
    (r ∘ a) k (hr.read a ha) hk
  readLine := by
    intro Z src a i j ha hk hj
    let q := r ∘ a
    let k (u : Z) := (layout (a u)).registeredPlace (i u)
    have fromQ := hr.read a ha
    have origin : Computes src (fun u => enc (q u).1) :=
      (Builds.first _ _ : Computes request (fun v : Q => enc v.1)).read q fromQ
    have head : Computes src (fun u => (Data.wireIndex S).inspect enc ⟨(q u).1,(k u).1⟩) :=
      (Data.wireIndex S).call origin
        (Book.listed (data.wires.read (fun u => (q u).1) origin) (Book.left hk))
    have pos : Tests src (fun u => (k u).2) := Known.finite fun b =>
      ((Book.right hk).finite.eq (.const _ b.val)).iff (fun _ => Fin.ext_iff.symm)
    have names := heads.querySector_read bound data ops q (fun u => (k u).1) fromQ (Book.left hk)
    exact heads.pointPacketLine_read joint panel ops (fun u => ⟨(q u).1,(k u).1⟩)
      (fun u => (k u).2) (fun u => ⟨chosen (q u) (k u).1,live (q u) (k u).1⟩)
      (fun u => size (a u) (i u)) (fun u => by
        simpa only [Fintype.card_fin] using (heads.queryWidth_bound bound joint
          (q u) (layout (a u)) (size (a u)) (i u)))
      j head pos names hj

end Holant.Oracle.Modular.TerminalProjectors
