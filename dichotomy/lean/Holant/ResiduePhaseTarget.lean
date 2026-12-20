import Holant.SharedTheorem
import Holant.MachineRegisteredMaskPortProof
import Holant.MachineRegisteredMaskFrameProof
import Holant.ResidueTerminalTraceTargetMask

/-! Read the target endpoint in the dual frame of its physical port. -/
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

variable (visit : PureInput heads joint t)

local notation "request" => visit.val.val.val.val
local notation "root" => (request).origin
local notation "site" => (((S root).formalIncidence (request).start).1)
local notation "idx" => Pauli.Sites.Selection.matrixAlphabet D
local notation "box" => Fintype.card (D × D)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 920000 in
shared_theorem PureKeyTrace.physical_target_frame
    (key : Key d box (J root))
    (trace : PureKeyTrace heads joint large small t first different align visit key) :=
  let k := trace.stamp.physicalJ
  let read := physical_slot% (heads.physical_slot_read (p := p) root)
    site (trace.stamp.row) (k.1) (k.2) (small root)
  let same := congrArg Prod.snd trace.stamp.physicalFinish
  let pull := trace.targetPullback_mask visit key
  scaled_numbered_across% idx (align.trans trace.stamp.secondLetter.symm) (trace.targetPullback visit key)
    (inferInstance : DecidableEq (MatrixIndex D)) ((request).finish.2) read same pull

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
