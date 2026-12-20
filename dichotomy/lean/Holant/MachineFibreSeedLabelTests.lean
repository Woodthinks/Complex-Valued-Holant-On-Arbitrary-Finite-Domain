import Holant.MachineFibreSeedActiveRead

/-! Only an occupied row with no transport partner is submitted to the product detector. -/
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
local instance seedLabelTestsAlgebra (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))

local notation "root₀" => (fun q : heads.SourceLiveVisit => q.val.val.origin)
local notation "row₀" => (fun q : heads.SourceLiveVisit => q.val.val)
local notation "live₀" => (heads.visitCompressedLive joint)
local notation "bond₀" => (heads.visitNumericalBond joint)


omit [∀ x,Fintype (J x)] in
theorem seed_label_on_active (large : ∀ x,d < p x) (recognize : heads.SeedRecognition joint large)
    (data : Data.InputData enc S) (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    {Y : Type} {source : Y → Word} (r : Y → Q)
    (M₀ : ∀ y,Relay.Label D (J (r y).origin))
    (hr : Computes source (fun y => code (r y)))
    (hM : MatRead source (l.pull (fun y => (r y).origin)) M₀)
    (live : ∀ y,live₀ (r y)) (alone : ∀ y,heads.sourceUnpaired joint (r y))
    (active : ∀ y,heads.pointPresent (r y).origin ((r y).start,visitSource (r y))) :
    Tests source (fun y => heads.pointLabel (r y).origin ((r y).start,visitSource (r y)) (M₀ y)) := by
  let q (y : Y) : heads.SourceLiveVisit :=
    ⟨⟨r y,heads.visit_compressed_sectors_live joint (r y) (live y)⟩,active y⟩
  apply (heads.read_seed_at joint large data extension arity q M₀ hr hM).iff
  intro y
  let u : SeedBranch.Input heads joint (heads.seedFullShape joint (q y)) := ⟨q y,rfl⟩
  exact recognize _ (Classical.choice (show Nonempty (SeedBranch.Input heads joint
    (heads.seedFullShape joint (q y))) from ⟨u⟩)) u (live y) (alone y) (M₀ y)

omit [∀ x,Fintype (J x)] in
theorem seed_label_tests (large : ∀ x,d < p x) (recognize : heads.SeedRecognition joint large)
    (data : Data.InputData enc S) (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests code live₀) (bondRead : Tests code bond₀) :
    heads.SeedLabelTests joint := by
  intro Y source r point M₀ hr pointRead hM
  obtain ⟨pe,ps⟩ := data.read_terminal_point r point hr pointRead
  have present := heads.point_present_read data extension.field r point hr pe ps
  let v (y : Y) := ((S (r y)).formalIncidence (point y).1).1
  have vertex := Book.first (((data.read r hr).formal_end pe).1)
  have ports₀ := (data.read r hr).pos id v (.identity _) vertex
  have labels : Listable source (fun y => Data.TerminalAlphabet.visitBook (r y) (point y).1) := by
    apply Book.list_functions ports₀
      (fun y => (Book.length (fun y => (S (r y)).pos (v y)) y).le.trans (arity (r y) (v y)))
    intro Z src₀ u i hu hi
    exact Book.list_fin (.const _ d)
  have tested : Tests source (fun y => ∃ a : (S (r y)).I (v y) → Fin d,
      let base : Q := ⟨r y,(point y).1,(point y).1,a⟩
      (visitSource base = (point y).2 ∧ live₀ base ∧ heads.sourceUnpaired joint base ∧
        heads.pointPresent (r y) (point y)) ∧ heads.pointLabel (r y) (point y) (M₀ y)) := by
    apply Book.any labels
    intro Z src₀ u a hu ha
    let base (z : Z) : Q := ⟨r (u z),(point (u z)).1,(point (u z)).1,a z⟩
    have call : Computes src₀ (fun z => code (base z)) :=
      Data.TerminalAlphabet.visitRequest_call (r ∘ u) (fun z => (point (u z)).1)
        (fun z => (point (u z)).1) a (hr.read _ hu) (pe.read _ hu) (pe.read _ hu) ha
    have eq := (visit_source_read data).read base call |>.eq (ps.read _ hu) (fun _ => Tape.number_unique)
    let good (z : Z) := visitSource (base z) = (point (u z)).2 ∧ live₀ (base z) ∧
      heads.sourceUnpaired joint (base z) ∧ heads.pointPresent (r (u z)) (point (u z))
    have hg : Tests src₀ good := eq.and ((liveRead.read base call).and
      (((heads.sourceUnpaired_read joint data extension.field bondRead).read base call).and (present.read _ hu)))
    apply Known.cases good hg
    · have active (z : {z // good z}) :
          heads.pointPresent (base z.val).origin ((base z.val).start,visitSource (base z.val)) := by
        rw [z.property.1]
        exact z.property.2.2.2
      have hp := heads.seed_label_on_active joint large recognize data extension arity (base ∘ Subtype.val)
        (fun z => M₀ (u z.val)) (call.pullback Subtype.val) ((hM.read u hu).read Subtype.val (.identity _))
        (fun z => z.property.2.1) (fun z => z.property.2.2.1) active
      apply hp.iff
      intro z
      change heads.pointLabel _ ((base z.val).start,visitSource (base z.val)) _ ↔ good z.val ∧ _
      rw [z.property.1]
      exact ⟨fun h => ⟨z.property,h⟩,fun h => h.2⟩
    · exact (Known.const _ False).iff fun z => ⟨False.elim,fun h => z.property h.1⟩
  apply tested.iff
  intro y
  constructor
  · rintro ⟨a,⟨eq,hl,un,pr⟩,mark⟩
    exact ⟨⟨pr,a,eq,hl,un⟩,mark⟩
  · rintro ⟨⟨pr,a,eq,hl,un⟩,mark⟩
    exact ⟨a,⟨eq,hl,un,pr⟩,mark⟩

end Holant.Oracle.Modular.TerminalProjectors
