import Holant.ResidueTerminalVisitPhysicalSource
import Holant.ResidueTerminalVisitPhysicalPorts

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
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

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
local notation "B" => (model root).model.placement.viewed

variable (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : (Fintype.card D) ^ 2 < p ((q.val.val.val).origin))

omit [(x : X) → Fintype (J x)] in
/-- The target uses the flipped end of the same request; this remains
valid when the source and target are distinct incidences of one loop. -/
theorem physicalAxis_eq_target (i : Holant.Oracle.Modular.ports (G root) v)
    (slot : ((W).item ⟨v,i⟩).L.I)
    (finish : Data.formalFlip (request).finish = routeFormalEnd (model := model) root ⟨⟨v,i⟩,slot⟩) :
    physicalAxis heads joint t q i slot = targetAxis heads joint t q := by
  let z₀ : (W).Formal := ⟨⟨v,i⟩,slot⟩
  have named : (Data.formalFlip (request).finish) = routeFormalEnd (model := model) root z₀ := finish
  have inc : (S root).formalIncidence (Data.formalFlip (request).finish) = z₀.1 :=
    (congrArg (S root).formalIncidence named).trans
      (routeFormalEnd_incidence (model := model) root z₀)
  have port : i = heads.visitTargetPort q.val :=
    cast_incident (L := (S root).I) ((S root).formalIncidence (Data.formalFlip (request).finish)) (r := v) i inc q.val.property.1.1.symm
  have axis := (routeFormalEnd_slot (model := model) root z₀).symm.trans
      (congrArg (S root).formalSlot named.symm)
  exact congrArg₂ Prod.mk (congrArg (portIndex heads joint t q) port) axis

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
