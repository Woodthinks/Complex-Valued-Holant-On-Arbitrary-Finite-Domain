import Holant.ExplicitApplication
import Holant.KernelExact
import Holant.ResiduePhaseTest
import Holant.ResiduePhaseRead
import Holant.ResiduePhaseSlice
import Holant.ResiduePhaseHitSlice
import Holant.ClassicalRouteBondPoint
import Holant.ChannelFlagWalkSeed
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
attribute [local instance] VisitBranch.letterNonempty
variable [∀ x,Algebra (J x) (Ω x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x) (small : ∀ x,(Fintype.card D) < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)

variable (different : (sourceAxis heads joint t first) ≠ (targetAxis heads joint t first)) (align : Letter (D := D) t (sourceAxis heads joint t first) ≃ Letter (D := D) t (targetAxis heads joint t first))

variable {heads joint large small t first different align}

variable (agree : ∀ x,(algebraMap (J x) (Ω x)) = (θ x).toRingHom)
  (book : ∀ x,NormalBook (model x).model) (visit : PureInput heads joint t)

local notation "request" => visit.val.val.val.val
local notation "root" => (request).origin
local notation "site" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
local notation "box" => Fintype.card (D × D)


set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1700000 in
shared_theorem PureKeyTrace.measured_angular
    (key : Key d box (J root))
    (trace : PureKeyTrace heads joint large small t first different align visit key)
    {u : ∀ w,Channel.Filtration.Local.Directions ((model root).model.scan.r.localDirections w)}
    (hu : (model root).model.Angular u) :=
  show MeasuredRow (model := model) (θ := θ) root key (by kernel_exact site) (by kernel_exact trace.stamp.row)
      (by kernel_exact trace.stamp.physicalI) (by kernel_exact trace.stamp.physicalJ) ((model root).model.phase + u) from by
    unfold MeasuredRow
    intro r ready bond
    refine bond.extract.elim fun paired => ?_
    refine (trace.angular_pair visit key hu ready.scalar_nonzero paired).elim fun c properties => ?_
    kernel_exact (apply_raw% (trace.physical_read agree visit key (scale := r)
      ((model root).model.scan.flat ((model root).model.phase + u)))
      ready bond paired c (properties.1) (properties.2))

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1700000 in
shared_theorem PureKeyTrace.measured_book
    (key : Key d box (J root))
    (trace : PureKeyTrace heads joint large small t first different align visit key)
    (hit : (W).hit ((model root).model.scan.r.updated (model root).model.scan.adjusted (book root).original)
      ((W).point site trace.stamp.row trace.stamp.physicalI)) :=
  show MeasuredRow (model := model) (θ := θ) root key (by kernel_exact site) (by kernel_exact trace.stamp.row)
      (by kernel_exact trace.stamp.physicalI) (by kernel_exact trace.stamp.physicalJ) (book root).original from by
    unfold MeasuredRow
    intro r ready bond
    with_unfolding_all
      have link : (W).localBond ((model root).model.scan.r.updated (model root).model.scan.adjusted (book root).original)
          ((W).point site trace.stamp.row trace.stamp.physicalI)
          ((W).point site trace.stamp.row trace.stamp.physicalJ) :=
        ⟨site,trace.stamp.row,r,ready,trace.stamp.physicalI,trace.stamp.physicalJ,bond,rfl,rfl⟩
      refine bond.extract.elim fun paired => ?_
      refine (trace.hit_pair book visit key ready.scalar_nonzero paired hit (link.hit.mp hit)).elim fun c properties => ?_
      kernel_exact (apply_raw% (trace.physical_read agree visit key (scale := r)
        ((model root).model.scan.flat (book root).original))
        ready bond paired c (properties.1) (properties.2))

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
