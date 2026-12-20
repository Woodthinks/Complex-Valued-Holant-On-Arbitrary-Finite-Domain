import Holant.MachineFibreLineLink
import Holant.MachineRelaySearch

/-! The labelled graph has a uniform membership test. A local edge ranges over the bounded words at one vertex. -/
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

open Oracle.Book

omit [(x : X) → Fintype (J x)] in
theorem lineLocal_read {Y : Type} {source : Y → Oracle.Word} (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests encoded₀ live₀) (bondRead : Tests encoded₀ bond₀) (selectedRead : keys₀) (r : Y → X)
    (p q : ∀ y,Data.TerminalPoint S d d (r y)) (P Q : ∀ y,label₀ (r y))
    (hr : Computes source (fun y => enc (r y)))
    (pe : Tape source (fun _ => endCode) (fun y => (p y).1))
    (ps : Tape source (fun _ => Tape.number) (fun y => (p y).2))
    (qe : Tape source (fun _ => endCode) (fun y => (q y).1))
    (qs : Tape source (fun _ => Tape.number) (fun y => (q y).2))
    (hp : MatRead source (l.pull r) P) (hq : MatRead source (l.pull r) Q) :
    Tests source (fun y => heads.lineLocal joint selected (r y) (p y) (q y) (P y) (Q y)) := by
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let v (y : Y) := ((S (r y)).formalIncidence (p y).1).1
  have node := Book.first (((data.read r hr).formal_end pe).1)
  have ports := (data.read r hr).pos id v (.identity _) node
  have labels : Listable source (fun y => Data.TerminalAlphabet.visitBook (r y) (p y).1) := by
    apply Book.list_functions ports
      (fun y => (Book.length (fun y => (S (r y)).pos (v y)) y).le.trans (arity (r y) (v y)))
    intro Z src u i hu hi
    exact Book.list_fin (.const _ d)
  have flip : Tape source (fun _ => endCode) (fun y => Data.formalFlip (q y).1) :=
    qe.fst.of_pair (Tape.of_bool (qe.snd.bool.map Bool.not))
  have localTest : Tests source (fun y => ∃ labels : (S (r y)).I (v y) → Fin d,
      let request : visit₀ := ⟨r y,(p y).1,Data.formalFlip (q y).1,labels⟩
      visitSource request = (p y).2 ∧ visitTarget request = (q y).2 ∧
        heads.lineVisit joint selected request (P y) (Q y)) := by
    apply Book.any labels
    intro Z src u a hu ha
    let ask (z : Z) : visit₀ := ⟨r (u z),(p (u z)).1,Data.formalFlip (q (u z)).1,a z⟩
    have call : Computes src (fun z => encoded₀ (ask z)) :=
      Data.TerminalAlphabet.visitRequest_call (r ∘ u) (fun z => (p (u z)).1) (fun z => Data.formalFlip (q (u z)).1) a
        (hr.read u hu) (pe.read u hu) (flip.read u hu) ha
    have sameP := (visit_source_read data).read ask call |>.eq (ps.read u hu) (fun _ => Tape.number_unique)
    have sameQ := (visit_target_read data).read ask call |>.eq (qs.read u hu) (fun _ => Tape.number_unique)
    exact sameP.and (sameQ.and (heads.lineVisit_read joint selected data ops liveRead bondRead
      selectedRead ask (fun z => P (u z)) (fun z => Q (u z)) call (hp.read u hu) (hq.read u hu)))
  exact (heads.point_present_read data ops r p hr pe ps).and
    ((heads.point_present_read data ops r q hr qe qs).and localTest)

omit [(x : X) → Fintype (J x)] in
theorem lineSearch (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    {m : ℕ} (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests encoded₀ live₀) (bondRead : Tests encoded₀ bond₀)
    (selectedRead : keys₀) (seeds : heads.SeedLabelTests joint) :
    Search enc index₀ l (fun x z => seed₀ x z.1 ∧ heads.pointLabel x z.1 z.2)
      (heads.lineLink joint selected) := by
  refine ⟨ops,data.terminal_point_count,seeds,?_⟩
  intro Y source r p q P Q hr pi qi hp hq
  obtain ⟨pe,ps⟩ := data.read_terminal_point r p hr pi
  obtain ⟨qe,qs⟩ := data.read_terminal_point r q hr qi
  exact ((heads.point_across_read data ops r p q hr pe ps qe qs).and (hp.eq hq)).or
    (heads.lineLocal_read joint selected data ops arity liveRead bondRead selectedRead
      r p q P Q hr pe ps qe qs hp hq)

end Holant.Oracle.Modular.TerminalProjectors
