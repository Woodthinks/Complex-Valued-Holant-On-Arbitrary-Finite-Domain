import Holant.ResidueTerminalVisitWord
import Holant.MachineFiniteShape
import Holant.ResidueTerminalVisitCompiled
import Holant.ResidueTerminalVisitLabelsPhysical

/-! Collect every independently selected port's joint shape into one
bounded finite-control signature for the actual visit request. -/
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
local instance alg (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)

def visitShapeAt (q : heads.LiveVisit) (i : Fin (length q)) : JointFrame.Shape (Fin d) d :=
  let port := (ports q).order.symm i
  joint.selectedShape (heads.visitPortHead q port) (q.val.labels port) (q.property port)

def visitShapeSize (q : heads.LiveVisit) (i : Fin (length q)) : ℕ :=
  (Fintype.equivFin (JointFrame.Shape (Fin d) d) (heads.visitShapeAt joint q i)).val

def visitShapeSignature (q : heads.LiveVisit) : Oracle.Sizes := ⟨length q,heads.visitShapeSize joint q⟩

omit [(x : X) → Fintype (J x)] in
theorem visit_shape_signature_read (data : Data.InputData enc S) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    Tests src (heads.visitShapeSignature joint) := by
  let _ : Nonempty (Fin d) := ⟨⟨0,Fintype.card_pos⟩⟩
  let base : heads.LiveVisit → Q := Subtype.val
  let root := fun q : heads.LiveVisit => q.val.origin
  have origin : Computes src (fun q => enc (root q)) := Data.TerminalAlphabet.visitRequest_origin.read base (.identity _)
  have vertex := (visit_node data).read base (.identity _)
  have listed := (data.read root origin).pos id node (.identity _) vertex
  have labels := (Data.TerminalAlphabet.visitRequest_fixed_labels (a := d) (b := d) data).read base (.identity _)
  let bound := Fintype.card (JointFrame.Shape (Fin d) d)
  have shape : ShapeRead src m bound (heads.visitShapeSize joint) := by
    refine ⟨listed.count,?_,?_,?_⟩
    · intro q
      exact (Book.length ports q).le.trans (arity q.val.origin (node q))
    · intro q i
      exact Nat.le_of_lt (Fintype.equivFin (JointFrame.Shape (Fin d) d)
        (heads.visitShapeAt joint q i)).isLt
    · intro Y source r i hr hi
      let port (y : Y) := (ports (r y)).order.symm (i y)
      have portRead : Read source (fun y => ports (r y)) port :=
        Book.at_slot (listed.read r hr) i hi
      have rootRead := origin.read r hr
      obtain ⟨wire,side⟩ := data.pin (root ∘ r) (fun y => node (r y)) port rootRead
        (vertex.read r hr) portRead
      let ask (y : Y) : Data.HeadRequest S := heads.visitPortHead (r y) (port y)
      have access : Computes source (fun y => (Data.wireIndex S).inspect enc (ask y)) :=
        (Data.wireIndex S).call rootRead (Book.listed (data.wires.read (root ∘ r) rootRead) wire)
      have selected := Book.known (Book.lookup (i := port) (listed.read r hr) (labels.read r hr) portRead)
      have known := joint.read_selectedShape ask (fun y => (r y).val.labels (port y))
        (fun y => (r y).property (port y)) access (selected.number Fin.val)
      exact (known.map (fun t => (Fintype.equivFin (JointFrame.Shape (Fin d) d) t).val)).number id
  exact shape.visible

def pureVisitLive (pure : Q → Prop)
    (q : heads.VisitPure (heads.visitCompressedLive joint) pure) : heads.LiveVisit :=
  ⟨q.val,heads.visit_compressed_sectors_live joint q.val q.property.1.2⟩

def pureVisitShape (pure : Q → Prop)
    (q : heads.VisitPure (heads.visitCompressedLive joint) pure) : Oracle.Sizes :=
  heads.visitShapeSignature joint (heads.pureVisitLive joint pure q)

omit [(x : X) → Fintype (J x)] in
theorem pure_visit_shape_read (pure : Q → Prop) (data : Data.InputData enc S) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    Tests (fun q : heads.VisitPure (heads.visitCompressedLive joint) pure => code q.val)
      (heads.pureVisitShape joint pure) :=
  (heads.visit_shape_signature_read joint data arity).read (heads.pureVisitLive joint pure) (.identity _)

omit [(x : X) → Fintype (J x)] in
theorem visit_compiled_from_joint_shapes (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) (extension : Extension.Indexed enc (Data.order S) l)
    {m : ℕ} (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) (pure : Q → Prop) (pureRead : Tests code pure)
    (key : ∀ t,∀ q : {q : heads.VisitPure (heads.visitCompressedLive joint) pure //
      heads.pureVisitShape joint pure q = t},Key d (Fintype.card (D × D)) (J q.val.val.origin))
    (read : ∀ t,Keys (fun q : {q : heads.VisitPure (heads.visitCompressedLive joint) pure //
      heads.pureVisitShape joint pure q = t} => code q.val.val)
      (l.pull (fun q => q.val.val.origin)) (key t)) :
    ∃ selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) pure,
      Key d (Fintype.card (D × D)) (J q.val.origin),
      Tape code (fun q => Tape.opt (keyCode (l.scalar q.origin)))
        (heads.visitCompiled (heads.visitCompressedLive joint) pure selected) ∧
      ∀ t q,selected q.val = key t q :=
  heads.visit_compiled_from_shapes (heads.visitCompressedLive joint) pure data ops
    (heads.visit_compressed_live_read joint data extension arity) pureRead
    (heads.pureVisitShape joint pure) (heads.pure_visit_shape_read joint pure data arity) key read

def visitShapeBondLocal
    (classify : ∀ t, {q : heads.LiveVisit // heads.visitShapeSignature joint q = t} → Prop)
    (q : heads.LiveVisit) : Prop :=
  classify (heads.visitShapeSignature joint q) ⟨q,rfl⟩

def visitShapeBond
    (classify : ∀ t, {q : heads.LiveVisit // heads.visitShapeSignature joint q = t} → Prop)
    (q : Q) : Prop :=
  heads.visitActive q ∧ guardedLive heads.visitPortSectorsLive (heads.visitShapeBondLocal joint classify) q

omit [(x : X) → Fintype (J x)] in
theorem visit_shape_bond_read (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (classify : ∀ t, {q : heads.LiveVisit // heads.visitShapeSignature joint q = t} → Prop)
    (branch : ∀ t,Tests (fun q : {q : heads.LiveVisit // heads.visitShapeSignature joint q = t} => code q.val.val)
      (classify t)) : Tests code (heads.visitShapeBond joint classify) := by
  have hlocal : Tests src (heads.visitShapeBondLocal joint classify) := by
    apply Known.from_shape (heads.visit_shape_signature_read joint data arity)
    intro t
    exact (branch t).cong fun q => by
      rcases q with ⟨q,rfl⟩
      rfl
  exact (heads.visit_active_read data ops).and
    (guardedLive_read heads.visitPortSectorsLive (heads.visitShapeBondLocal joint classify)
      (heads.visit_port_sectors_live_read data ops) hlocal)

end Holant.Oracle.Modular.TerminalProjectors
