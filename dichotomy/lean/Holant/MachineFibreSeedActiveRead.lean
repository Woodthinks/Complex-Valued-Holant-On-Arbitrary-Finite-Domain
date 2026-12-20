import Holant.MachineFibreSeedRecognition

/-! The branch name depends only on the padded letter sizes and the distinguished slot. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Physical Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
local notation "src" => (fun q : heads.LiveVisit => code q.val)
local notation "node" => (fun q : heads.LiveVisit => ((S q.val.origin).formalIncidence q.val.start).1)
local notation "ports" => (fun q : heads.LiveVisit => (S q.val.origin).pos (node q))
local notation "length" => (fun q : heads.LiveVisit => (ports q).entries.length)
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)


variable {p : X → ℕ} [∀ x,CharP (J x) (p x)]
local instance seedActiveReadAlgebra (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))

local notation "root₀" => (fun q : heads.SourceLiveVisit => q.val.val.origin)
local notation "row₀" => (fun q : heads.SourceLiveVisit => q.val.val)
local notation "live₀" => (heads.visitCompressedLive joint)
local notation "bond₀" => (heads.visitNumericalBond joint)


omit [∀ x,Fintype (J x)] in
theorem read_seed_at (large : ∀ x,d < p x) (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    {Y : Type} {source : Y → Word} (r : Y → heads.SourceLiveVisit)
    (M₀ : ∀ y,Relay.Label D (J (root₀ (r y))))
    (hr : Computes source (fun y => code (row₀ (r y))))
    (hM : MatRead source (l.pull (root₀ ∘ r)) M₀) :
    Tests source (fun y => heads.seedReadout joint large (r y) (M₀ y)) := by
  apply Known.from_shape ((heads.seed_full_shape_read joint data arity).read r hr)
  intro t
  let Z := {y : Y // heads.seedFullShape joint (r y) = t}
  let get (y : Z) : SeedBranch.Input heads joint t := ⟨r y.val,y.property⟩
  by_cases exists₀ : Nonempty (SeedBranch.Input heads joint t)
  · let first := Classical.choice exists₀
    have call : Computes (fun z : Z => source z.val) (fun z => code (get z).val.val.val) :=
      hr.pullback Subtype.val
    have test := SeedBranch.readout_test heads joint t first large data extension get
      (fun z => M₀ z.val) call (hM.read Subtype.val (.identity _))
    apply test.iff
    rintro ⟨y,rfl⟩
    rfl
  · exact (Known.const _ False).iff fun y => False.elim (exists₀ ⟨get y⟩)

omit [∀ x,Fintype (J x)] in
theorem sourceUnpaired_read (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (bondRead : Tests code bond₀) : Tests code (heads.sourceUnpaired joint) := by
  let x (q : Q) := q.origin
  have hx : Computes code (fun q => enc (x q)) := Data.TerminalAlphabet.visitRequest_origin
  have start := Data.TerminalAlphabet.visitRequest_start («S» := S) (a := d) (b := d) (enc := enc)
  have labels := Data.TerminalAlphabet.visitRequest_labels (a := d) (b := d) («S» := S) (enc := enc)
  apply Book.all (Data.list_ends ((data.read x hx).formal_size d))
  intro Z tape w t hw ht
  have flip : Tape tape (fun _ => endCode) (fun z => Data.formalFlip (t z)) :=
    ht.fst.of_pair (Tape.of_bool (ht.snd.bool.map Bool.not))
  let request (z : Z) : Q := ⟨x (w z),(w z).start,Data.formalFlip (t z),(w z).labels⟩
  have call : Computes tape (fun z => code (request z)) :=
    Data.TerminalAlphabet.visitRequest_call (x ∘ w) (fun z => (w z).start)
      (fun z => Data.formalFlip (t z)) (fun z => (w z).labels)
      (hx.read w hw) (start.read w hw) flip (labels.read w hw)
  exact ((visit_is_local data).read request call).imp
    (((heads.visit_port_sectors_live_read data ops).read request call).and
      (((heads.visit_active_read data ops).read request call).and (bondRead.read request call))).not

end Holant.Oracle.Modular.TerminalProjectors
