import Holant.ResiduePhaseRowSelection
import Holant.ResiduePhaseRowDelivery
import Holant.ResidueTerminalTraceAt
import Holant.ResiduePhaseUnique

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
attribute [local instance] VisitBranch.letterNonempty
open Oracle.Transfer UniformNormalMenus

variable [∀ x,Algebra (J x) (Ω x)] [∀ x,IsScalarTower (K x) (J x) (Ω x)]
  (agree : ∀ x,(algebraMap (J x) (Ω x)) = (θ x).toRingHom)
  (book : ∀ x,NormalBook (model x).model)
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))


local notation "box" => Fintype.card (D × D)
local notation "sel" => (fun x => (model x).model.scan.Selection)
local notation "loc" => (fun z => ((S z).formalIncidence))

omit [∀ x,Fintype (J x)] [∀ x,IsScalarTower (K x) (J x) (Ω x)] [∀ x,Algebra (J x) (Ω x)] in
private theorem RowFor.record
    (P : ∀ x : X,Key d box (J x) → ∀ v : Fin (G x).vertices,
      (sel x).LabelsAt v → (sel x).Positions v → (sel x).Positions v → Prop)
    (q : Data.TerminalAlphabet.VisitRequest S d d)
    (key : Key d box (J q.origin))
    (a : (sel q.origin).LabelsAt (loc q.origin q.start).1)
    (i j : (sel q.origin).Positions (loc q.origin q.start).1)
    (labels : (heads.visitPhysicalRows q a).val = q.labels)
    (source : q.start = routeFormalEnd (model := model) q.origin
      ⟨⟨(loc q.origin q.start).1,i.1⟩,i.2⟩)
    (dest : Data.formalFlip q.finish = routeFormalEnd (model := model) q.origin
      ⟨⟨(loc q.origin q.start).1,j.1⟩,j.2⟩)
    (actual : P q.origin key (loc q.origin q.start).1 a i j) :
    RowFor heads P q key :=
  ⟨a,i,j,labels,source,dest,actual⟩

set_option maxHeartbeats 1250000 in
abbrev PureKeyTrace.rowCert
    (P : ∀ x : X,Key d box (J x) → ∀ v : Fin (G x).vertices,
      (sel x).LabelsAt v → (sel x).Positions v → (sel x).Positions v → Prop)
    (check : ∀ t (first : Input heads joint t)
      (diff : sourceAxis heads joint t first ≠ targetAxis heads joint t first)
      (align : Letter (D := D) t (sourceAxis heads joint t first) ≃
        Letter (D := D) t (targetAxis heads joint t first))
      (z : PureInput heads joint t) (key : Key d box (J z.val.val.val.val.origin))
      (small : ∀ x,d < p x)
      (r : PureKeyTrace heads joint large small t first diff align z key),
        P z.val.val.val.val.origin key ((loc z.val.val.val.val.origin z.val.val.val.val.start).1)
          r.stamp.row r.stamp.physicalI r.stamp.physicalJ)
    (shape : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))
    (a : Input heads joint shape)
    (diff : sourceAxis heads joint shape a ≠ targetAxis heads joint shape a)
    (align : Letter (D := D) shape (sourceAxis heads joint shape a) ≃
      Letter (D := D) shape (targetAxis heads joint shape a))
    (z : PureInput heads joint shape) (key : Key d box (J z.val.val.val.val.origin))
    (small : ∀ x,d < p x)
    (trace : PureKeyTrace heads joint large small shape a diff align z key) :=
  RowFor.record heads P z.val.val.val.val key trace.stamp.row trace.stamp.physicalI
    trace.stamp.physicalJ trace.stamp.labels trace.stamp.physicalStart
    trace.stamp.physicalFinish (check shape a diff align z key small trace)

set_option maxHeartbeats 1400000 in
abbrev PureKeyTrace.rowAtBranch
    (P : ∀ x : X,Key d box (J x) → ∀ v : Fin (G x).vertices,
      (sel x).LabelsAt v → (sel x).Positions v → (sel x).Positions v → Prop)
    (check : ∀ t (first : Input heads joint t)
      (diff : sourceAxis heads joint t first ≠ targetAxis heads joint t first)
      (align : Letter (D := D) t (sourceAxis heads joint t first) ≃
        Letter (D := D) t (targetAxis heads joint t first))
      (z : PureInput heads joint t) (key : Key d box (J z.val.val.val.val.origin))
      (small : ∀ x,d < p x)
      (r : PureKeyTrace heads joint large small t first diff align z key),
        P z.val.val.val.val.origin key ((loc z.val.val.val.val.origin z.val.val.val.val.start).1)
          r.stamp.row r.stamp.physicalI r.stamp.physicalJ)
    (shape : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (z : PureInput heads joint shape)
    (key : Key d box (J z.val.val.val.val.origin))
    (cert : TraceInput heads joint large shape z key) :=
  Exists.elim cert fun a ha => ha.elim fun diff hd => hd.elim fun align ht =>
    ht.elim fun trace => PureKeyTrace.rowCert heads joint large P check shape a
      diff align z key _ trace

set_option maxHeartbeats 1200000 in
abbrev PureTraceAt.recordedRow
    (P : ∀ x : X,Key d box (J x) → ∀ v : Fin (G x).vertices,
      (sel x).LabelsAt v → (sel x).Positions v → (sel x).Positions v → Prop)
    (check : ∀ t (first : Input heads joint t)
      (diff : sourceAxis heads joint t first ≠ targetAxis heads joint t first)
      (align : Letter (D := D) t (sourceAxis heads joint t first) ≃
        Letter (D := D) t (targetAxis heads joint t first))
      (z : PureInput heads joint t) (key : Key d box (J z.val.val.val.val.origin))
      (small : ∀ x,d < p x)
      (r : PureKeyTrace heads joint large small t first diff align z key),
        P z.val.val.val.val.origin key ((loc z.val.val.val.val.origin z.val.val.val.val.start).1)
          r.stamp.row r.stamp.physicalI r.stamp.physicalJ)
    (k : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint)) :=
  PureKeyTrace.rowAtBranch heads joint large P check _ (chosenInput heads joint k)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
