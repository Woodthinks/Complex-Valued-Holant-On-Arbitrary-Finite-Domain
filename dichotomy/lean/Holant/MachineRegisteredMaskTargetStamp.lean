import Holant.MachineRegisteredMaskTargetFormula
import Holant.ResidueTerminalPairStamp

/-! The physical target letter agrees with the numbered letter of the searched slot. -/
set_option autoImplicit false
set_option quotPrecheck false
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
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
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

local notation "S" => (terminalData T G ρ e i₀ z)

namespace VisitBranch

section
variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection

variable (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)

local notation "axis" => (targetAxis heads joint t first)

set_option maxHeartbeats 55000 in
private abbrev targetSlot_of_port (u : (W).Positions v)
    (port : Data.formalFlip (request).finish = routeFormalEnd (model := model) root ⟨⟨v,u.1⟩,u.2⟩) :=
  targetSlot_stamped heads joint t first q a labels large u.1 u.2 port

set_option maxHeartbeats 55000 in
private abbrev targetSlot_of_number (u : (W).Positions v)
    (port : Data.formalFlip (request).finish = routeFormalEnd (model := model) root ⟨⟨v,u.1⟩,u.2⟩)
    (letter : (W).Row v a u ≃ Letter (D := D) t axis)
    (same : physicalAxis heads joint t q u.1 u.2 = axis) :=
  targetSlot_of_port heads joint t first q a labels large u port
    letter
    (congrArg (Letter (D := D) t) same)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 55000 in
private abbrev targetSlot_of_position (u : (W).Positions v)
    (port : Data.formalFlip (request).finish = routeFormalEnd (model := model) root ⟨⟨v,u.1⟩,u.2⟩)
    (letter : (W).Row v a u ≃ Letter (D := D) t axis)
    (same : physicalAxis heads joint t q u.1 u.2 = axis)
    (numbered : letter = (physicalAxisLetter heads joint t q a labels (large root) u).trans
      (Equiv.cast (congrArg (Letter (D := D) t) same))) :=
  targetSlot_of_number heads joint t first q a labels large u port letter same
    (by
      unfold physicalAxis at numbered
      with_reducible exact numbered)

end

variable (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)
  (align : Letter (D := D) t (sourceAxis heads joint t first) ≃
    Letter (D := D) t (targetAxis heads joint t first))

variable {heads joint large t first align}

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 65000 in
abbrev PhysicalPairStamp.target_named (x : PureInput heads joint t)
    (stamp : PhysicalPairStamp heads joint large t first align x) :=
  targetSlot_of_position heads joint t first x.val
    (by with_reducible_and_instances exact stamp.row)
    (by with_reducible_and_instances exact stamp.labels) large
    (by with_reducible_and_instances exact stamp.physicalJ)
    (by with_reducible_and_instances exact stamp.physicalFinish)
    (by with_reducible_and_instances exact stamp.secondLetter)
    (by with_reducible_and_instances exact stamp.physicalTarget)
    (by with_reducible_and_instances exact stamp.secondLetter_eq)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
