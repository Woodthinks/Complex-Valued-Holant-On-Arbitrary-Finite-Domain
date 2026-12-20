import Holant.MachineRegisteredMaskPortAligned
import Holant.MachineRegisteredMaskPortIdentity
import Holant.MachineRegisteredMaskPortAgreement
import Holant.MachineRegisteredMaskAligned
import Holant.MachineRegisteredMaskAgreement
import Holant.MachineRegisteredMaskFormula
import Holant.MachineRegisteredMaskPortSeed
import Holant.MachineRegisteredMaskTargetName
import Holant.MachineRegisteredMaskPortDirect
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Oracle.Transfer Descent Many.Restart Pauli Pauli.Sites.Selection Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "idx" => Pauli.Sites.Selection.matrixAlphabet D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection

variable (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (i : Holant.Oracle.Modular.ports (G ((q.val.val.val).origin)) ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (slot : (((model ((q.val.val.val).origin)).model.scan.Selection).item ⟨((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1),i⟩).L.I)

local notation "axis" => (targetAxis heads joint t first)


private abbrev targetSlot_agreement :=
  (axisLetter_identity heads joint t q a labels (large root) ⟨i,slot⟩).symm

abbrev targetSlot_stamped
    (finish : Data.formalFlip (q.val.val.val).finish = routeFormalEnd (model := model) root ⟨⟨v,i⟩,slot⟩) :=
  heads.name_at_physical joint root v a i slot (large root)
    (slotShape (D := D) t (axis).1) (axis).2 (slotShape (D := D) t (portIndex heads joint t q i))
    (physical_shape_at_port heads joint t q a labels (large root) i)
    (targetSlot_agreement heads joint t q a labels large i slot)
    (congrArg (Letter (D := D) t)
      ((physicalAxis_eq_target heads joint t q i slot finish).trans (targetAxis_constant heads joint t q first)))
    (request).finish.2 (targetSlot_numbered heads joint t first q a labels large i slot finish)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
