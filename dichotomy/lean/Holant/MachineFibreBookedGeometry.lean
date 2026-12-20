import Holant.ResidueTerminalVisitNumericalBond
import Holant.ResidueTerminalBookLayout
import Holant.ResidueTerminalPhysicalRequestLive
import Holant.ResidueTerminalPointWire
import Holant.ResidueTerminalSeedMatch
import Holant.ResidueTerminalVisitRecover
import Holant.ClassicalBranchScale

/-! The numerical visit tests recover the registered slots of the booked
model. Nonzero local rescalings preserve the seeds and every link. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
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
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local instance bookedGeometryAlgebra (x : X) : Algebra (S x).K (J x) :=
  inferInstanceAs (Algebra (K x) (J x))
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

open Oracle.Transfer UniformNormalMenus

variable (book : ∀ x,NormalBook (model x).model)
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

local notation "source₀" => (heads.visitCompressedLive joint)
local notation "bond₀" => (heads.visitNumericalBond joint)



/-- Exact agreement on every occupied row, independently of the chosen nonzero normalization. -/
def BookedBondMatch : Prop :=
  ∀ (x : X) (u : (model x).model.scan.Selection.Point)
    (a : (model x).model.scan.Selection.LabelsAt u.1.1) (c : ℂ)
    (ready : Change.Ready (c • (model x).model.scan.Selection.ketAt (heads.bookInput book x) u.1.1 a))
    (t : (model x).model.scan.Selection.Positions u.1.1),
    bond₀ (heads.physicalVisitRequest x u a t) ↔ ready.Bond ⟨u.1.2,u.2.2⟩ t

omit [∀ x,Fintype (J x)] in
theorem booked_reach_of_geometry (agree : heads.BookedBondMatch joint book) :
    (∀ x u,heads.pointFreeSeed source₀ bond₀ x (heads.encodePoint x u) ↔
      (model x).model.scan.Selection.starts ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase) u) ∧
    (∀ x u v,heads.pointStep source₀ bond₀ x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      (model x).model.scan.Selection.link ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase) u v) := by
  let input := heads.bookInput book
  let flat := heads.bookInput_flat book
  let bond := heads.visitNumericalBond joint
  have pair (x : X) (u v : (model x).model.scan.Selection.Point) :=
    heads.pointLocalBond_iff_physical_compressed x joint bond (input x) (flat x)
      (heads.physicalVisitRequest_live_iff joint book x) (agree x) u v
  constructor
  · intro x u
    exact (heads.pointFreeSeed_iff_physical x joint bond (input x) (flat x)
      (heads.physicalVisitRequest_live_iff joint book x) (agree x) (pair x) u).trans
      ⟨(book x).scaled.symm.starts,(book x).scaled.starts⟩
  · intro x u v
    exact (heads.pointStep_iff_link x (input x) (pair x) u v).trans
      ⟨(book x).scaled.symm.link,(book x).scaled.link⟩


end Holant.Oracle.Modular.TerminalProjectors
