import Holant.ResidueRegisteredPanel
import Holant.ResidueTerminalVisitNumericalBond
import Holant.ResidueTerminalPointBond

/-! A formal endpoint carries a numerical copy of a registered line in the common coordinates of its wire head. -/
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

local notation "node₀" => (fun (x : X) (p : point₀ x) => (⟨x,(S x).formalWire p.1⟩ : Head))
local notation "slot₀" => (fun (x : X) (p : point₀ x) => (S x).formalSlot p.1)

def pointLabel (x : X) (p : point₀ x) (M : label₀ x) : Prop :=
  ∃ nz : heads.P (node₀ x p) p.2 ≠ 0,
    ∃ i,heads.pointHolds (node₀ x p) (slot₀ x p) ⟨p.2,nz⟩ i M

def pointLabelsExist (x : X) (p : point₀ x) : Prop :=
  ∀ nz : heads.P (node₀ x p) p.2 ≠ 0,
    ∀ i,∃ M,heads.pointHolds (node₀ x p) (slot₀ x p) ⟨p.2,nz⟩ i M

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
    (l.pull Sigma.fst) heads.P heads.guardedSlot)

local notation "seed₀" => (heads.pointFreeSeed (heads.visitCompressedLive joint) (heads.visitNumericalBond joint))

def SeedLabelTests : Prop :=
  ∀ {Y : Type} {code : Y → Oracle.Word} (t : Y → X)
    (i : ∀ y,point₀ (t y)) (M : ∀ y,label₀ (t y)),
    Computes code (fun y => enc (t y)) → ((index₀).pull t).Item false (fun _ => True) code i →
    MatRead code (l.pull t) M → Tests code (fun y => seed₀ (t y) (i y) ∧ heads.pointLabel (t y) (i y) (M y))

def SeedLabelsExist : Prop :=
  ∀ x p,seed₀ x p → heads.pointLabelsExist x p

end Holant.Oracle.Modular.TerminalProjectors
