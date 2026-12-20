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

private theorem PairCoordinates.witness
    {P1 : Type}
    {P2 : ∀ (_ : P1), Prop}
    {P3 : Type}
    {P4 : Type}
    {P5 : ∀ (_ : P3) (_ : P4), Prop}
    {P6 : ∀ (_ : P1) (_ : P3), Type}
    {P7 : ∀ (_ : P1) (_ : P4), Type}
    {P8 : ∀ (_ : P1) (_ : P3) (_ : P4), Type}
    {P9 : ∀ (_ : P3), Prop}
    {P10 : ∀ (_ : P4), Prop}
    {P11 : ∀ (_ : P3), Prop}
    {P12 : ∀ (_ : P4), Prop}
    {P13 : ∀ (row : P1) (_ : P2 row) (physicalI : P3) (_ : P6 row physicalI) (_ : P9 physicalI), Prop}
    {P14 : ∀ (row : P1) (_ : P2 row) (physicalJ : P4) (_ : P7 row physicalJ) (_ : P10 physicalJ), Prop}
    {P15 : Type}
    {P16 : Type}
    {P17 : ∀ (row : P1) (physicalI : P3) (physicalJ : P4) (_ : P5 physicalI physicalJ) (_ : P6 row physicalI) (_ : P7 row physicalJ) (_ : P8 row physicalI physicalJ) (_ : P15), Prop}
    {P18 : ∀ (_ : P15) (_ : P16), Prop}
    (stamp : PairCoordinates P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18)
    (R : P1 → P3 → P4 → Prop)
    (cert : R stamp.row stamp.physicalI stamp.physicalJ) :
    ∃ a i j, P2 a ∧ P11 i ∧ P12 j ∧ R a i j :=
  ⟨stamp.row, stamp.physicalI, stamp.physicalJ, stamp.labels, stamp.physicalStart, stamp.physicalFinish, cert⟩

def RowFor
    (P : ∀ x : X,Key d box (J x) → ∀ v : Fin (G x).vertices,
      (sel x).LabelsAt v → (sel x).Positions v → (sel x).Positions v → Prop)
    (q : Data.TerminalAlphabet.VisitRequest S d d)
    (key : Key d box (J q.origin)) : Prop :=
  let w := (loc q.origin q.start).1
  ∃ (a : (sel q.origin).LabelsAt w) (i j : (sel q.origin).Positions w),
    (heads.visitPhysicalRows q a).val = q.labels ∧
    q.start = routeFormalEnd (model := model) q.origin ⟨⟨w,i.1⟩,i.2⟩ ∧
    Data.formalFlip q.finish = routeFormalEnd (model := model) q.origin ⟨⟨w,j.1⟩,j.2⟩ ∧
    P q.origin key w a i j

set_option maxHeartbeats 1200000 in
abbrev PureKeyTrace.rowFor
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
    (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))
    (first : Input heads joint t)
    (diff : sourceAxis heads joint t first ≠ targetAxis heads joint t first)
    (align : Letter (D := D) t (sourceAxis heads joint t first) ≃
      Letter (D := D) t (targetAxis heads joint t first))
    (z : PureInput heads joint t) (key : Key d box (J z.val.val.val.val.origin))
    (small : ∀ x,d < p x)
    (trace : PureKeyTrace heads joint large small t first diff align z key) :=
  PairCoordinates.witness trace.stamp
    (P z.val.val.val.val.origin key ((loc z.val.val.val.val.origin z.val.val.val.val.start).1))
    (check t first diff align z key small trace)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
