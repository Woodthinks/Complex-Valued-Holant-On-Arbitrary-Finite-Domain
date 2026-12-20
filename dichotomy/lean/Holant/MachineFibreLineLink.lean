import Holant.MachineFibrePointLabel
import Holant.MachineFibreLineAction
import Holant.ResidueTerminalVisitCompiled

/-! One candidate projector is transported at a time. A wire keeps the same head label and a local pair uses the selected numerical transition. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]

  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩


open Channel Channel.Filtration.Physical Oracle.Chart.JointFrame Oracle.Chart.Transfer Oracle.Chart.Weyl
local notation "Head" => Data.HeadRequest S
local notation "source₀" => (Data.wireIndex S).inspect enc

open Oracle.Propagation
local notation "origin" => (fun w : heads.MarkedHead => w.val.1.1)
local notation "index₀" => (Data.terminalPointIndex («S» := S) (a := d) (b := d))
local notation "point₀" => (Data.TerminalPoint S d d)
local notation "label₀" => (fun x => Relay.Label D (J x))

open Oracle.Transfer
local notation "visit₀" => Data.TerminalAlphabet.VisitRequest S d d
local notation "encoded₀" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
    (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
local notation "live₀" => (heads.visitCompressedLive joint)
local notation "bond₀" => (heads.visitNumericalBond joint)
local notation "seed₀" => (heads.pointFreeSeed live₀ bond₀)
local notation "step₀" => (heads.pointStep live₀ bond₀)
local notation "chosen₀" => (heads.VisitPure live₀ bond₀)
local notation "active₀" => (fun u : visit₀ => heads.visitOccupied live₀ u ∧ bond₀ u)
local notation "num₀" => Pauli.Sites.Selection.matrixAlphabet D
local notation "keys₀" => Keys (fun u : chosen₀ => encoded₀ u.val)
    (l.pull (fun u => u.val.origin)) selected

def lineVisit (u : visit₀) (P Q : label₀ u.origin) : Prop :=
  ∃ h : active₀ u,Q = lineAction num₀ u.start.2 u.finish.2 (selected ⟨u,h⟩).2.2 P

def lineLocal (x : X) (a b : point₀ x) (P Q : label₀ x) : Prop :=
  heads.pointPresent x a ∧ heads.pointPresent x b ∧
  ∃ labels : (S x).I (((S x).formalIncidence a.1).1) → Fin d,
    let u : visit₀ := ⟨x,a.1,Data.formalFlip b.1,labels⟩
    visitSource u = a.2 ∧ visitTarget u = b.2 ∧ heads.lineVisit joint selected u P Q

def lineLink (x : X) (a b : point₀ x × label₀ x) : Prop :=
  (heads.pointAcross x a.1 b.1 ∧ a.2 = b.2) ∨ heads.lineLocal joint selected x a.1 b.1 a.2 b.2

omit [(x : X) → Fintype (J x)] in
theorem lineLink_step (x : X) (a b : point₀ x) (P Q : label₀ x)
    (h : heads.lineLink joint selected x (a,P) (b,Q)) : step₀ x a b := by
  rcases h with ⟨across,_⟩ | ⟨ha,hb,labels,src,tgt,⟨⟨active,live⟩,bond⟩,_⟩
  · exact .inl across
  · exact .inr ⟨ha,hb,labels,active.1,src,tgt,live,bond⟩

omit [(x : X) → Fintype (J x)] in
theorem lineVisit_read (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (liveRead : Tests encoded₀ live₀) (bondRead : Tests encoded₀ bond₀)
    (selectedRead : keys₀) {Y : Type} {src : Y → Oracle.Word}
    (u : Y → visit₀) (P Q : ∀ y,label₀ (u y).origin)
    (hu : Computes src (fun y => encoded₀ (u y)))
    (hp : MatRead src (l.pull (fun y => (u y).origin)) P)
    (hq : MatRead src (l.pull (fun y => (u y).origin)) Q) :
    Tests src (fun y => heads.lineVisit joint selected (u y) (P y) (Q y)) := by
  let yes (y : Y) := active₀ (u y)
  let A := {y // yes y}
  let request (a : A) : chosen₀ := ⟨u a.val,a.property⟩
  let call : A → Oracle.Word := fun a => src a.val
  have active : Tests src yes :=
    ((heads.visit_occupied_read data ops liveRead).and bondRead).read u hu
  apply guardedLive_read yes (fun a => Q a.val = lineAction num₀ (u a.val).start.2
    (u a.val).finish.2 (selected (request a)).2.2 (P a.val)) active
  have access : Computes call (fun a => encoded₀ (u a.val)) := hu.read Subtype.val (.identity _)
  have graph := ops.read (fun a : A => (u a.val).origin)
    (Data.TerminalAlphabet.visitRequest_origin.read (fun a : A => u a.val) access)
  have srcSide := (Data.TerminalAlphabet.visitRequest_start.read (fun a : A => u a.val) access).snd.bool
  have dstSide := (Data.TerminalAlphabet.visitRequest_finish.read (fun a : A => u a.val) access).snd.bool
  exact (hq.read Subtype.val (.identity _)).eq (lineAction_read graph num₀ srcSide dstSide
    (selectedRead.read request access) (hp.read Subtype.val (.identity _)))

end Holant.Oracle.Modular.TerminalProjectors
