import Holant.ResiduePhaseApply
import Holant.KernelExact
import Holant.ResiduePhasePairedRead
import Holant.ResiduePhaseSource
import Holant.ResiduePhaseTarget
import Holant.ResiduePhaseConnector
import Holant.ResidueTerminalTracePureComparison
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
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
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
variable [∀ x,Algebra (J x) (Ω x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x) (small : ∀ x,(Fintype.card D) < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)

variable (different : (sourceAxis heads joint t first) ≠ (targetAxis heads joint t first)) (align : Letter (D := D) t (sourceAxis heads joint t first) ≃ Letter (D := D) t (targetAxis heads joint t first))

variable {heads joint large small t first different align}

variable (agree : ∀ x,(algebraMap (J x) (Ω x)) = (θ x).toRingHom)
  (visit : PureInput heads joint t)

local notation "request" => visit.val.val.val.val
local notation "root" => (request).origin
local notation "site" => (((S root).formalIncidence (request).start).1)
local notation "Sel" => (model root).model.scan.Selection
local notation "idx" => Pauli.Sites.Selection.matrixAlphabet D
local notation "box" => Fintype.card (D × D)
local notation "spin" => (fun k : (Sel).Positions site =>
  ((model root).playback.frame (model root).gauge ⟨site,k.1⟩).routeSpin)
local notation "slots" => (model root).model.placement.slots

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1800000 in
/- A measured pair is compared in the ordinary frames. The scaling
is shared by both ends of the pair. The return bridge uses the reciprocal. -/
shared_theorem PureKeyTrace.physical_read
    (key : Key d box (J root))
    (trace : PureKeyTrace heads joint large small t first different align visit key) :=
    paired_reading%
      (read_paired (W := Sel) (A := Letter (D := D) t (sourceAxis heads joint t first))
        (model root).model.place (θ root).toRingHom)
      site (trace.stamp.row) (trace.stamp.physicalI) (trace.stamp.physicalJ)
      (trace.stamp.firstLetter.symm) (align.trans trace.stamp.secondLetter.symm)
      (Plan.Viewed.rowFrame (W := Sel) (I := Holant.Oracle.Modular.ports (G root)) (slots) site trace.stamp.row trace.stamp.physicalI)
      (Plan.Viewed.rowFrame (W := Sel) (I := Holant.Oracle.Modular.ports (G root)) (slots) site trace.stamp.row trace.stamp.physicalJ)
      d key (trace.stamp.pair.submatrix id align) (trace.stamp.pairBack) (trace.stamp.pairInverse)
      (trace.sourcePullback visit key) (trace.targetPullback visit key)
      (spin trace.stamp.physicalI) ((spin trace.stamp.physicalJ).dual)
      (trace.physical_source_frame visit key) (trace.physical_target_frame visit key)
      (trace.pure_comparison_of_lift agree visit key)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
