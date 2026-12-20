import Holant.ResidueTerminalVisitQuery
import Holant.MachineTerminalJointWordRead
import Holant.MachineRouteGuardedLive
import Holant.ResidueTerminalVisitLive
import Holant.MachineTerminalPortLiveEquiv

/-! Each live route request tabulates its actual input ports using the
head, sector and joint shape chosen at that particular incidence. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Physical Oracle.Chart
  Oracle.Chart.Transfer Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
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

abbrev LiveVisit := {q : Q // heads.visitPortSectorsLive q}

def visitPortHead (q : heads.LiveVisit) (i : (S q.val.origin).I (((S q.val.origin).formalIncidence q.val.start).1)) :
    Data.HeadRequest S :=
  ⟨q.val.origin,edge (S q.val.origin).pin (((S q.val.origin).formalIncidence q.val.start).1) i⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)
  (word : ∀ q : heads.LiveVisit,((terminalData T G ρ e i₀ z) q.val.origin).I ((((terminalData T G ρ e i₀ z) q.val.origin).formalIncidence q.val.start).1) →
    Σ t : JointFrame.Shape (Fin (Fintype.card D)) (Fintype.card D),JointFrame.ShapeWord t)
  (shape : ∀ (q : heads.LiveVisit) i,(joint.books (q.val.labels i)).shape
    ⟨heads.visitPortHead q i,q.property i⟩ = (word q i).1)

def visitPortWord (q : heads.LiveVisit)
    (i : (S q.val.origin).I (((S q.val.origin).formalIncidence q.val.start).1)) : Fin d :=
  joint.dynamicDigit (heads.visitPortHead q) q.val.labels q.property (word q) (shape q) i

omit [(x : X) → Fintype (J x)] in
theorem visit_port_word_read (data : Data.InputData enc S)
    (words : ∀ {Y : Type} {src : Y → Word} (r : Y → heads.LiveVisit)
      (i : ∀ y,(S (r y).val.origin).I (((S (r y).val.origin).formalIncidence (r y).val.start).1)),
      Computes src (fun y => code (r y).val) →
      Read src (fun y => (S (r y).val.origin).pos (((S (r y).val.origin).formalIncidence (r y).val.start).1)) i →
      Tests src (fun y => word (r y) (i y))) :
    Read (fun q : heads.LiveVisit => code q.val)
      (fun q => Book.functions ((S q.val.origin).pos (((S q.val.origin).formalIncidence q.val.start).1))
        (fun _ => Book.fixed (Fin d))) (heads.visitPortWord joint word shape) := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let _ : Nonempty (Fin d) := ⟨⟨0,Fintype.card_pos⟩⟩
  let base : heads.LiveVisit → Q := Subtype.val
  have node := (visit_node data).read base (.identity _)
  let v (q : heads.LiveVisit) := ((S q.val.origin).formalIncidence q.val.start).1
  let root (q : heads.LiveVisit) := q.val.origin
  have origin : Computes (fun q : heads.LiveVisit => code q.val) (fun q => enc (root q)) :=
    Data.TerminalAlphabet.visitRequest_origin.read base (.identity _)
  have ports := (data.read root origin).pos id v (.identity _) node
  have labels := (Data.TerminalAlphabet.visitRequest_fixed_labels (a := d) (b := d) data).read base (.identity _)
  apply joint.read_dynamicWord _ heads.visitPortHead (fun q => q.val.labels)
    (fun q i => q.property i) word shape ports
  · intro Y src r i hr hi
    have hr' := origin.read r hr
    obtain ⟨wire,side⟩ := data.pin (root ∘ r) (fun y => v (r y)) i hr' (node.read r hr) hi
    exact (Data.wireIndex S).call hr' (Book.listed (data.wires.read (root ∘ r) hr') wire)
  · intro Y src r i hr hi
    exact Book.known (Book.lookup (ports.read r hr) (labels.read r hr) hi)
  · exact words

omit [(x : X) → Fintype (J x)] in
theorem visit_port_word_read_at {Y : Type} {source : Y → Word} (r : Y → heads.LiveVisit)
    (hr : Computes source (fun y => code (r y).val)) (data : Data.InputData enc S)
    (words : ∀ y,(S (r y).val.origin).I (((S (r y).val.origin).formalIncidence (r y).val.start).1) →
      Σ t : JointFrame.Shape (Fin d) d,JointFrame.ShapeWord t)
    (shape' : ∀ y i,(joint.books ((r y).val.labels i)).shape
      ⟨heads.visitPortHead (r y) i,(r y).property i⟩ = (words y i).1)
    (wordRead : ∀ {Z : Type} {src : Z → Word} (u : Z → Y)
      (i : ∀ z,(S (r (u z)).val.origin).I (((S (r (u z)).val.origin).formalIncidence (r (u z)).val.start).1)),
      Computes src (fun z => source (u z)) →
      Read src (fun z => (S (r (u z)).val.origin).pos
        (((S (r (u z)).val.origin).formalIncidence (r (u z)).val.start).1)) i →
      Tests src (fun z => words (u z) (i z))) :
    Read source (fun y => Book.functions ((S (r y).val.origin).pos
      (((S (r y).val.origin).formalIncidence (r y).val.start).1)) (fun _ => Book.fixed (Fin d)))
      (fun y i => joint.dynamicDigit (heads.visitPortHead (r y)) (r y).val.labels
        (r y).property (words y) (shape' y) i) := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let _ : Nonempty (Fin d) := ⟨⟨0,Fintype.card_pos⟩⟩
  let root' := fun y => (r y).val.origin
  let site' := fun y => ((S (root' y)).formalIncidence (r y).val.start).1
  have origin : Computes source (fun y => enc (root' y)) := Data.TerminalAlphabet.visitRequest_origin.read (Subtype.val ∘ r) hr
  have node := (visit_node data).read (Subtype.val ∘ r) hr
  have labels := (Data.TerminalAlphabet.visitRequest_fixed_labels (a := d) (b := d) data).read (Subtype.val ∘ r) hr
  have ports := (data.read root' origin).pos id site' (.identity _) node
  apply joint.read_dynamicWord _ (fun y => heads.visitPortHead (r y)) (fun y => (r y).val.labels)
    (fun y i => (r y).property i) words shape' ports
  · intro Z src u i hu hi
    have hroot := origin.read u hu
    obtain ⟨wire,side⟩ := data.pin (root' ∘ u) (fun z => site' (u z)) i hroot (node.read u hu) hi
    exact (Data.wireIndex S).call hroot (Book.listed (data.wires.read (root' ∘ u) hroot) wire)
  · intro Z src u i hu hi
    exact Book.known (Book.lookup (ports.read u hu) (labels.read u hu) hi)
  · exact wordRead

section Native

local instance visitAlgebra (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))

local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable {I : Type} [Fintype I] [DecidableEq I] {B : I → Type}
  [∀ i,Fintype (B i)] [∀ i,Nonempty (B i)]
  (nativeWord : ∀ q : heads.LiveVisit,Pauli.Change.Config B →
    ((terminalData T G ρ e i₀ z) q.val.origin).I ((((terminalData T G ρ e i₀ z) q.val.origin).formalIncidence q.val.start).1) → Fin (Fintype.card D))

local notation "root" => (fun q : heads.LiveVisit => q.val.origin)
local notation "src" => (fun q : heads.LiveVisit => code q.val)
local notation "site" => (fun q : heads.LiveVisit => ((S q.val.origin).formalIncidence q.val.start).1)
local notation "up" => (fun w : Data.HeadRequest (S ∘ root) => (⟨w.1.val.origin,w.2⟩ : Data.HeadRequest S))

omit [(x : X) → Fintype (J x)] in
theorem visitPortAccess : Computes ((Data.wireIndex (S ∘ root)).inspect src)
    (fun w => (Data.wireIndex S).inspect enc (up w)) :=
  (Data.wireIndex S).call ((Data.TerminalAlphabet.visitRequest_origin.read (fun q : heads.LiveVisit => q.val) (.identity src)).read Sigma.fst (Data.wireIndex (S ∘ root)).origin)
    (Data.wireIndex (S ∘ root)).element

def visitNativeLive (q : heads.LiveVisit) : Prop :=
  @Data.terminalPortNativeKet heads.LiveVisit D I _ B src
      (fun y => S y.val.origin) (fun y => J y.val.origin) (fun _ => inferInstance) (fun _ => inferInstance)
      (l.pull root) d (fun w => heads.P (up w)) (joint.sectors.read up heads.visitPortAccess) site
    (fun q => q.val.labels) nativeWord q ≠ 0

def visitInputLive : Q → Prop :=
  guardedLive heads.visitPortSectorsLive (heads.visitNativeLive joint nativeWord)

def visitInputPure (pure : heads.LiveVisit → Prop) : Q → Prop :=
  guardedLive heads.visitPortSectorsLive pure

omit [∀ (i : I), Nonempty (B i)] [(x : X) → Fintype (J x)] in
theorem visit_native_live_read (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l)
    (letters : ∀ z : Pauli.Change.Config B,Read src
      (fun q => functions ((S q.val.origin).pos (site q)) (fun _ => Book.fixed (Fin d)))
      (fun q => nativeWord q z)) :
    Tests src (heads.visitNativeLive joint nativeWord) := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let origin : Computes src (fun q => enc (root q)) := Data.TerminalAlphabet.visitRequest_origin.read (fun q : heads.LiveVisit => q.val) (.identity src)
  let data' := data.read root origin
  have node := (visit_node data).read (fun q : heads.LiveVisit => q.val) (.identity src)
  have labels := (Data.TerminalAlphabet.visitRequest_fixed_labels (a := d) (b := d) data).read (fun q : heads.LiveVisit => q.val) (.identity src)
  exact @Data.InputData.terminal_port_native_live heads.LiveVisit D I _ _ _ _ B _ src
      (fun y => S y.val.origin) (fun y => J y.val.origin) (fun _ => inferInstance) (fun _ => inferInstance)
      (l.pull root) d _ (fun w => heads.P (up w)) (joint.sectors.read up heads.visitPortAccess) site (fun q => q.val.labels)
    nativeWord data' (extension.read root origin) node labels letters

omit [(x : X) → Fintype (J x)] in
theorem visit_native_bond_read (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l)
    (letters : ∀ z : Pauli.Change.Config B,Read src
      (fun q => functions ((S q.val.origin).pos (site q)) (fun _ => Book.fixed (Fin d)))
      (fun q => nativeWord q z))
    (i j : I) (different : i ≠ j) (align : B i ≃ B j)
    {P₀ : ∀ q : heads.LiveVisit,Matrix (B i) (B i) (J q.val.origin)}
    (hp : MatRead src (l.pull root) P₀) {pure : heads.LiveVisit → Prop}
    (bond : ∀ q,((P₀ q).trace ≠ 1 ∧ OneLine
      (Matrix.of (Oracle.Chart.Weyl.flattenPair i j different
        (f := @Data.terminalPortNativeKet heads.LiveVisit D I _ B src
      (fun y => S y.val.origin) (fun y => J y.val.origin) (fun _ => inferInstance) (fun _ => inferInstance)
      (l.pull root) d (fun w => heads.P (up w)) (joint.sectors.read up heads.visitPortAccess) site
          (fun q => q.val.labels) nativeWord) align q))) ↔ pure q) :
    Tests src pure := by
  let origin : Computes src (fun q => enc (root q)) := Data.TerminalAlphabet.visitRequest_origin.read (fun q : heads.LiveVisit => q.val) (.identity src)
  let data' := data.read root origin
  have node := (visit_node data).read (fun q : heads.LiveVisit => q.val) (.identity src)
  have labels := (Data.TerminalAlphabet.visitRequest_fixed_labels (a := d) (b := d) data).read (fun q : heads.LiveVisit => q.val) (.identity src)
  exact @Data.InputData.read_terminal_port_native_bond heads.LiveVisit D I _ _ _ _ B _ _ src
      (fun y => S y.val.origin) (fun y => J y.val.origin) (fun _ => inferInstance) (fun _ => inferInstance)
      (l.pull root) d _ (fun w => heads.P (up w)) (joint.sectors.read up heads.visitPortAccess) site
    (fun q => q.val.labels) nativeWord data' (extension.read root origin) node labels letters
    i j different align P₀ hp pure bond

omit [(x : X) → Fintype (J x)] [∀ (i : I), Nonempty (B i)] in
/-- A fixed-shape subproblem can pull the same terminal frames back to
its own encoded inputs, without imposing that shape on other visits. -/
theorem visit_native_live_read_at {Y : Type} {source : Y → Word} (r : Y → heads.LiveVisit)
    (hr : Computes source (fun y => code (r y).val)) (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l)
    (letters : ∀ y,Pauli.Change.Config B →
      (S (r y).val.origin).I (((S (r y).val.origin).formalIncidence (r y).val.start).1) → Fin d)
    (read : ∀ z : Pauli.Change.Config B,Read source
      (fun y => functions ((S (r y).val.origin).pos (((S (r y).val.origin).formalIncidence (r y).val.start).1))
        (fun _ => Book.fixed (Fin d))) (fun y => letters y z)) :
    let root' := fun y => (r y).val.origin
    let site' := fun y => ((S (root' y)).formalIncidence (r y).val.start).1
    let up' := fun w : Data.HeadRequest (S ∘ root') => (⟨root' w.1,w.2⟩ : Data.HeadRequest S)
    let access : Computes ((Data.wireIndex (S ∘ root')).inspect source)
        (fun w => (Data.wireIndex S).inspect enc (up' w)) :=
      (Data.wireIndex S).call
        ((Data.TerminalAlphabet.visitRequest_origin.read (Subtype.val ∘ r) hr).read Sigma.fst (Data.wireIndex (S ∘ root')).origin)
        (Data.wireIndex (S ∘ root')).element
    Tests source (fun y => @Data.terminalPortNativeKet Y D I _ B source
      (fun y => S (r y).val.origin) (fun y => J (r y).val.origin) (fun _ => inferInstance) (fun _ => inferInstance)
      (l.pull root') d (fun w => heads.P (up' w)) (joint.sectors.read up' access) site'
      (fun y => (r y).val.labels) letters y ≠ 0) := by
  let root' := fun y => (r y).val.origin
  let site' := fun y => ((S (root' y)).formalIncidence (r y).val.start).1
  let up' := fun w : Data.HeadRequest (S ∘ root') => (⟨root' w.1,w.2⟩ : Data.HeadRequest S)
  let origin : Computes source (fun y => enc (root' y)) := Data.TerminalAlphabet.visitRequest_origin.read (Subtype.val ∘ r) hr
  let access : Computes ((Data.wireIndex (S ∘ root')).inspect source)
      (fun w => (Data.wireIndex S).inspect enc (up' w)) :=
    (Data.wireIndex S).call (origin.read Sigma.fst (Data.wireIndex (S ∘ root')).origin)
      (Data.wireIndex (S ∘ root')).element
  let data' := data.read root' origin
  have node := (visit_node data).read (Subtype.val ∘ r) hr
  have labels := (Data.TerminalAlphabet.visitRequest_fixed_labels (a := d) (b := d) data).read (Subtype.val ∘ r) hr
  exact @Data.InputData.terminal_port_native_live Y D I _ _ _ _ B _ source
      (fun y => S (r y).val.origin) (fun y => J (r y).val.origin) (fun _ => inferInstance) (fun _ => inferInstance)
      (l.pull root') d _ (fun w => heads.P (up' w)) (joint.sectors.read up' access) site'
    (fun y => (r y).val.labels) letters data' (extension.read root' origin) node labels read

omit [(x : X) → Fintype (J x)] [∀ (i : I), Nonempty (B i)] in
theorem visit_compressed_iff_native_at {Y : Type} {source : Y → Word} (r : Y → heads.LiveVisit)
    (hr : Computes source (fun y => code (r y).val))
    (letters : ∀ y,Pauli.Change.Config B →
      (S (r y).val.origin).I (((S (r y).val.origin).formalIncidence (r y).val.start).1) → Fin d)
    (complete :
      let root' := fun y => (r y).val.origin
      let site' := fun y => ((S (root' y)).formalIncidence (r y).val.start).1
      let up' := fun w : Data.HeadRequest (S ∘ root') => (⟨root' w.1,w.2⟩ : Data.HeadRequest S)
      let access : Computes ((Data.wireIndex (S ∘ root')).inspect source)
          (fun w => (Data.wireIndex S).inspect enc (up' w)) :=
        (Data.wireIndex S).call
          ((Data.TerminalAlphabet.visitRequest_origin.read (Subtype.val ∘ r) hr).read Sigma.fst (Data.wireIndex (S ∘ root')).origin)
          (Data.wireIndex (S ∘ root')).element
      let frame := joint.sectors.read up' access
      ∀ y (a : ∀ i,Oracle.Chart.SectorCarrier
        (frame.size (Data.portHead («S» := fun y => S (r y).val.origin) site' y i) ((r y).val.labels i))),
        ∃ z : Pauli.Change.Config B,∀ i,letters y z i =
          frame.padLetter (Data.portHead («S» := fun y => S (r y).val.origin) site' y i) ((r y).val.labels i) (a i)) :
    let root' := fun y => (r y).val.origin
    let site' := fun y => ((S (root' y)).formalIncidence (r y).val.start).1
    let up' := fun w : Data.HeadRequest (S ∘ root') => (⟨root' w.1,w.2⟩ : Data.HeadRequest S)
    let access : Computes ((Data.wireIndex (S ∘ root')).inspect source)
        (fun w => (Data.wireIndex S).inspect enc (up' w)) :=
      (Data.wireIndex S).call
        ((Data.TerminalAlphabet.visitRequest_origin.read (Subtype.val ∘ r) hr).read Sigma.fst (Data.wireIndex (S ∘ root')).origin)
        (Data.wireIndex (S ∘ root')).element
    ∀ y,heads.visitCompressedLive joint (r y).val ↔
      @Data.terminalPortNativeKet Y D I _ B source
      (fun y => S (r y).val.origin) (fun y => J (r y).val.origin) (fun _ => inferInstance) (fun _ => inferInstance)
      (l.pull root') d (fun w => heads.P (up' w)) (joint.sectors.read up' access) site'
        (fun y => (r y).val.labels) letters y ≠ 0 := by
  let root' := fun y => (r y).val.origin
  let site' := fun y => ((S (root' y)).formalIncidence (r y).val.start).1
  let up' := fun w : Data.HeadRequest (S ∘ root') => (⟨root' w.1,w.2⟩ : Data.HeadRequest S)
  let origin : Computes source (fun y => enc (root' y)) := Data.TerminalAlphabet.visitRequest_origin.read (Subtype.val ∘ r) hr
  let access : Computes ((Data.wireIndex (S ∘ root')).inspect source)
      (fun w => (Data.wireIndex S).inspect enc (up' w)) :=
    (Data.wireIndex S).call (origin.read Sigma.fst (Data.wireIndex (S ∘ root')).origin)
      (Data.wireIndex (S ∘ root')).element
  intro _ _ _ _ y
  have h := @Data.terminalPortSectorValue_live_iff Y D I _ _ _ B _ source
      (fun y => S (r y).val.origin) (fun y => J (r y).val.origin) (fun _ => inferInstance) (fun _ => inferInstance)
      (l.pull root') d (fun w => heads.P (up' w)) (joint.sectors.read up' access) site'
    (fun y => (r y).val.labels) letters complete y
  exact h

omit [(x : X) → Fintype (J x)] in
theorem visit_native_bond_read_at {Y : Type} {source : Y → Word} (r : Y → heads.LiveVisit)
    (hr : Computes source (fun y => code (r y).val)) (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l)
    (letters : ∀ y,Pauli.Change.Config B →
      (S (r y).val.origin).I (((S (r y).val.origin).formalIncidence (r y).val.start).1) → Fin d)
    (read : ∀ z : Pauli.Change.Config B,Read source
      (fun y => functions ((S (r y).val.origin).pos (((S (r y).val.origin).formalIncidence (r y).val.start).1))
        (fun _ => Book.fixed (Fin d))) (fun y => letters y z))
    (i j : I) (different : i ≠ j) (align : B i ≃ B j)
    {P₀ : ∀ y,Matrix (B i) (B i) (J (r y).val.origin)}
    (hp : MatRead source (l.pull (fun y => (r y).val.origin)) P₀) {pure : Y → Prop}
    (bond :
      let root' := fun y => (r y).val.origin
      let site' := fun y => ((S (root' y)).formalIncidence (r y).val.start).1
      let up' := fun w : Data.HeadRequest (S ∘ root') => (⟨root' w.1,w.2⟩ : Data.HeadRequest S)
      let access : Computes ((Data.wireIndex (S ∘ root')).inspect source)
          (fun w => (Data.wireIndex S).inspect enc (up' w)) :=
        (Data.wireIndex S).call
          ((Data.TerminalAlphabet.visitRequest_origin.read (Subtype.val ∘ r) hr).read Sigma.fst (Data.wireIndex (S ∘ root')).origin)
          (Data.wireIndex (S ∘ root')).element
      ∀ y,((P₀ y).trace ≠ 1 ∧ OneLine
        (Matrix.of (Oracle.Chart.Weyl.flattenPair i j different
          (f := @Data.terminalPortNativeKet Y D I _ B source
      (fun y => S (r y).val.origin) (fun y => J (r y).val.origin) (fun _ => inferInstance) (fun _ => inferInstance)
      (l.pull root') d (fun w => heads.P (up' w)) (joint.sectors.read up' access) site'
            (fun y => (r y).val.labels) letters) align y))) ↔ pure y) :
    Tests source pure := by
  let root' := fun y => (r y).val.origin
  let site' := fun y => ((S (root' y)).formalIncidence (r y).val.start).1
  let up' := fun w : Data.HeadRequest (S ∘ root') => (⟨root' w.1,w.2⟩ : Data.HeadRequest S)
  let origin : Computes source (fun y => enc (root' y)) := Data.TerminalAlphabet.visitRequest_origin.read (Subtype.val ∘ r) hr
  let access : Computes ((Data.wireIndex (S ∘ root')).inspect source)
      (fun w => (Data.wireIndex S).inspect enc (up' w)) :=
    (Data.wireIndex S).call (origin.read Sigma.fst (Data.wireIndex (S ∘ root')).origin)
      (Data.wireIndex (S ∘ root')).element
  let data' := data.read root' origin
  have node := (visit_node data).read (Subtype.val ∘ r) hr
  have labels := (Data.TerminalAlphabet.visitRequest_fixed_labels (a := d) (b := d) data).read (Subtype.val ∘ r) hr
  exact @Data.InputData.read_terminal_port_native_bond Y D I _ _ _ _ B _ _ source
      (fun y => S (r y).val.origin) (fun y => J (r y).val.origin) (fun _ => inferInstance) (fun _ => inferInstance)
      (l.pull root') d _ (fun w => heads.P (up' w)) (joint.sectors.read up' access) site'
    (fun y => (r y).val.labels) letters data' (extension.read root' origin) node labels read
    i j different align P₀ hp pure bond

omit [∀ (i : I), Nonempty (B i)] [(x : X) → Fintype (J x)] in
theorem visit_input_live_read (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l)
    (letters : ∀ z : Pauli.Change.Config B,Read src
      (fun q => functions ((S q.val.origin).pos (site q)) (fun _ => Book.fixed (Fin d)))
      (fun q => nativeWord q z)) : Tests code (heads.visitInputLive joint nativeWord) :=
  guardedLive_read heads.visitPortSectorsLive (heads.visitNativeLive joint nativeWord)
    (heads.visit_port_sectors_live_read data ops)
    (heads.visit_native_live_read joint nativeWord data extension letters)

omit [(x : X) → Fintype (J x)] in
theorem visit_input_pure_read (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) (pure : heads.LiveVisit → Prop)
    (pureRead : Tests src pure) : Tests code (heads.visitInputPure pure) :=
  guardedLive_read heads.visitPortSectorsLive pure (heads.visit_port_sectors_live_read data ops) pureRead

end Native

end Holant.Oracle.Modular.TerminalProjectors
