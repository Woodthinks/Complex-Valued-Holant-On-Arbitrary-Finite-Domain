import Holant.MachineRegisteredDispatchShape
import Holant.ResidueTerminalVisitExpandedGauge
import Holant.ResidueTerminalPureKeyTrace
import Holant.ResidueSeedDimension
import Holant.ResiduePhaseNumberedStep
import Holant.ResidueTerminalTraceAt

/-! Express the slot expansion in the coordinates attached to one pure
visit before choosing any family of columns. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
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
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
attribute [local instance] VisitBranch.letterNonempty branchPureAlgebra
open Oracle.Transfer UniformNormalMenus

variable (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))

local notation "Z" => (PureInput heads joint t)
local notation "visitOf" => (fun z : Z => z.val.val.val.val)
local notation "root" => (fun z : Z => (visitOf z).origin)
local notation "site" => (fun z : Z => (((S (root z)).formalIncidence (visitOf z).start).1))
local notation "W" => (fun z : Z => (model (root z)).model.scan.Selection)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1500000 in
omit [∀ x,Fintype (J x)] in
theorem expand_at_pure_visit (z : Z) (row : (W z).LabelsAt (site z))
    (labels : (heads.visitPhysicalRows (visitOf z) row).val = (visitOf z).labels) :
    ∃ (c : Ω (root z))
      (U V : ∀ k : Axis (D := D) t,Matrix (Letter (D := D) t k) (Letter (D := D) t k) (Ω (root z))),
      c ≠ 0 ∧ (∀ k,U k * V k = 1 ∧ V k * U k = 1) ∧
      (fun y => θ (root z) (nativeKet heads joint t z.val y)) =
        c • (Weyl.kron U *ᵥ (fun y => Descent.reduce (model (root z)).model.place
          (model (root z)).model.actualPrimal (site z)
          ((model (root z)).model.placement.viewed.word (site z) row
            ((physicalRowEquiv heads joint t z.val row labels (large (root z))).symm y)))) ∧
      PhysicalGaugeSpec heads joint large t z row labels U V := by
  have gauge := nativeKet_expanded_product_gauge_with_slots heads joint t
    z.val row labels (large (root z))
  refine gauge.elim fun c h => h.elim fun U h' => h'.elim fun V cert => ?_
  refine ⟨c,U,V,cert.1,cert.2.1,?_,?_⟩
  · with_reducible exact cert.2.2.1
  · unfold PhysicalGaugeSpec
    with_reducible_and_instances exact cert.2.2.2

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
