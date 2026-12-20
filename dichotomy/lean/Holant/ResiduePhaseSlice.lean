import Holant.ResiduePhaseBookStamp
import Holant.ResiduePhaseAngularPair
import Holant.ResiduePhaseRow
import Holant.ResidueTerminalTracePairAlong
import Holant.ResidueTerminalTraceAt
/-! An angular lift of the measured numerical coefficient uses the same
physical axes, the same spectator assignment and the same reindexings. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Oracle.Transfer Descent Many.Restart Pauli Pauli.Sites.Selection Change UniformNormalMenus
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

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := bookPalette D b M N) (E := bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
variable [∀ x,Algebra (J x) (Ω x)] [∀ x,IsScalarTower (K x) (J x) (Ω x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x) (small : ∀ x,(Fintype.card D) < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)

local notation "Z" => (PureInput heads joint t)
local notation "q" => (fun z : Z => z.val.val.val.val)
local notation "root" => (fun z : Z => (q z).origin)
local notation "site" => (fun z : Z => (((S (root z)).formalIncidence (q z).start).1))
local notation "W" => (fun z : Z => (model (root z)).model.scan.Selection)
local notation "i" => (sourceAxis heads joint t first)
local notation "j" => (targetAxis heads joint t first)

variable (different : (sourceAxis heads joint t first) ≠ (targetAxis heads joint t first)) (align : Letter (D := D) t (sourceAxis heads joint t first) ≃ Letter (D := D) t (targetAxis heads joint t first))

variable {heads joint large small t first different align}

open Pauli.Sites.Selection.Plan.Viewed

attribute [local instance] VisitBranch.letterNonempty

private abbrev PhysicalPairStamp.angular_matrix
    (z : Z) (stamp : PhysicalPairStamp heads joint large t first align z) :=
  NormalBook.angular_stamp (n := (model (root z)).model) (site z) align stamp

private abbrev PhysicalPairStamp.angular_lift
    (z : Z) (stamp : PhysicalPairStamp heads joint large t first align z)
    (u : ∀ w,Channel.Filtration.Local.Directions ((model (root z)).model.scan.r.localDirections w))
    (hu : (model (root z)).model.Angular u) (scale : ℂ) :=
  PhysicalPairStamp.angular_matrix z stamp u hu scale

abbrev PureKeyTrace.angular_pair
    (z : Z) (key : Key d (Fintype.card (D × D)) (J (root z)))
    (trace : PureKeyTrace heads joint large small t first different align z key)
    {u : ∀ w,Channel.Filtration.Local.Directions ((model (root z)).model.scan.r.localDirections w)}
    (hu : (model (root z)).model.Angular u)
    {scale : ℂ} (scaleLive : scale ≠ 0)
    (paired : Paired (scale • (W z).ketAt ((model (root z)).model.scan.r.updated
      (model (root z)).model.scan.adjusted ((model (root z)).model.phase + u)) (site z) trace.stamp.row)
        trace.stamp.physicalI trace.stamp.physicalJ) :=
  PhysicalPairStamp.angular_lift z trace.stamp u hu scale scaleLive paired

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
