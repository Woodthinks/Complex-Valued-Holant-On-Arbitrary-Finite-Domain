import Holant.MachineRegisteredMaskPullback
import Holant.MachineRegisteredMaskTargetStamp
import Holant.MachineRegisteredMaskPoint
import Holant.ResiduePhaseTracePull
import Holant.MachineRouteOrientedPullback

/-! Pull back the searched target slot using the axis, orientation and letter numbering retained by the trace. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3500000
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

local notation "Z" => (PureInput heads joint t)
local notation "i" => (sourceAxis heads joint t first)

variable (different : (sourceAxis heads joint t first) ≠ (targetAxis heads joint t first)) (align : Letter (D := D) t (sourceAxis heads joint t first) ≃ Letter (D := D) t (targetAxis heads joint t first))

variable {heads joint large small t first different align}

set_option maxHeartbeats 85000 in
private abbrev PureKeyTrace.target_maskGauge (z : Z)
    (key : Key d (Fintype.card (D × D)) (J ((z.val.val.val.val).origin)))
    (trace : PureKeyTrace heads joint large small t first different align z key) :=
  let readLetter := trace.stamp.secondLetter_eq
  PhysicalGaugeSpec.gauge_at (heads := heads) (joint := joint) (large := large)
    (t := t) (k := targetAxis heads joint t first) z trace.localGauge (small ((z.val.val.val.val).origin)) trace.stamp.physicalJ
    trace.stamp.physicalTarget trace.stamp.secondLetter (by with_reducible_and_instances exact readLetter)

set_option maxHeartbeats 85000 in
private abbrev PureKeyTrace.target_maskReading (z : Z)
    (key : Key d (Fintype.card (D × D)) (J ((z.val.val.val.val).origin)))
    (trace : PureKeyTrace heads joint large small t first different align z key) :=
  PhysicalPairStamp.target_named (heads := heads) (joint := joint) (large := large)
    (t := t) (first := first) (align := align) z trace.stamp

variable (visit : PureInput heads joint t)
local notation "request" => visit.val.val.val.val
local notation "root" => (request).origin

set_option maxHeartbeats 360000 in
/-- Compare both matrices of the pulled-back lift with the physical mask. -/
abbrev PureKeyTrace.targetPullback_mask
    (key : Key d (Fintype.card (D × D)) (J root))
    (trace : PureKeyTrace heads joint large small t first different align visit key) :=
  as_shared_proof%
    let g := PureKeyTrace.target_maskGauge (heads := heads) (joint := joint) (large := large)
      (small := small) (t := t) (first := first) (different := different) (align := align) visit key trace
    let read := PureKeyTrace.target_maskReading (heads := heads) (joint := joint) (large := large)
      (small := small) (t := t) (first := first) (different := different) (align := align) visit key trace
    let eq₀ := congrArg Prod.snd trace.stamp.physicalFinish
    let inv := trace.targetInverse visit key
    target_pullback% g read (Letter (D := D) t i)
      (inferInstance : Fintype (Letter (D := D) t i))
      (inferInstance : DecidableEq (Letter (D := D) t i)) eq₀ align inv

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
