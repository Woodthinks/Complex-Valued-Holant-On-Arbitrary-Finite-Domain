import Holant.MachineFibreMarkedOrder
import Holant.MachineFibreLineLift

/-! A uniformly readable seed test and the transfer on a single local pair suffice to order the lines at every marked head. -/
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

local notation "holds₀" => (fun w : heads.MarkedHead =>
  heads.pointHolds w.val.1 w.val.2.1 (heads.markedSector w))
local notation "reach₀" => (fun x => Oracle.Propagation.closure (seed₀ x) (step₀ x))

omit [∀ x,Fintype (J x)] in
theorem markedAddress_site (w : heads.MarkedHead) :
    (S (origin w)).formalWire (heads.markedAddress w).1 = w.val.1.2 ∧
    (S (origin w)).formalSlot (heads.markedAddress w).1 = w.val.2.1 := by
  have h := finProdFinEquiv.symm_apply_apply ((S (origin w)).wires.order w.val.1.2,w.val.2.1)
  exact ⟨(congrArg (fun p => (S (origin w)).wires.order.symm p.1) h).trans
    ((S (origin w)).wires.order.symm_apply_apply _),congrArg Prod.snd h⟩

omit [∀ x,Fintype (J x)] in
theorem markedAddress_label (w : heads.MarkedHead) (M : label₀ (origin w)) :
    heads.pointLabel (origin w) (heads.markedAddress w) M ↔ ∃ i,holds₀ w i M := by
  dsimp only [pointLabel]
  rw [(heads.markedAddress_site w).1,(heads.markedAddress_site w).2]
  exact ⟨fun ⟨_,i,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨w.property.choose,i,h⟩⟩

omit [∀ x,Fintype (J x)] in
theorem markedAddress_all (w : heads.MarkedHead)
    (h : ∀ i,∃ M,heads.lineAt (origin w) (heads.markedAddress w) i M) :
    ∀ i,∃ M,holds₀ w i M := by
  dsimp only [lineAt,lineCount] at h
  rw [(heads.markedAddress_site w).1,(heads.markedAddress_site w).2] at h
  intro i
  obtain ⟨M,_,read⟩ := h i
  exact ⟨M,read⟩

theorem linePanel (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    {m : ℕ} (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveRead : Tests encoded₀ live₀) (bondRead : Tests encoded₀ bond₀)
    (selectedRead : keys₀) (seedTests : heads.SeedLabelTests joint)
    (seedCopies : heads.SeedLabelsExist joint) (valid : heads.LocalLineTransport joint selected)
    (reach : ∀ w : heads.MarkedHead,reach₀ (origin w) (heads.markedAddress w)) :
    Nonempty heads.MarkedPointPanel := by
  have all (w : heads.MarkedHead) := heads.markedAddress_all w
    (heads.labelsExist_of_reach joint selected seedCopies valid (origin w)
      (heads.markedAddress w) (reach w))
  choose P certificate using all
  refine heads.markedPanel_of_search data
    (heads.lineSearch joint selected data ops arity liveRead bondRead selectedRead seedTests)
    (heads.lineLift joint selected seedCopies valid) reach P ?_ ?_ certificate
  · intro w i j eq
    exact heads.pointHolds_distinct w.val.1 w.val.2.1 (heads.markedSector w) w.property i j
      (certificate w i) (eq.symm ▸ certificate w j)
  · intro w M
    rw [heads.markedAddress_label]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨i,heads.pointHolds_unique _ _ _ i (certificate w i) h⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,certificate w i⟩

end Holant.Oracle.Modular.TerminalProjectors
