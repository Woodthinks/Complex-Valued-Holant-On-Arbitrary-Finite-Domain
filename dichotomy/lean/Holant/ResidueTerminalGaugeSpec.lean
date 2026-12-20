import Holant.ResidueTerminalVisitBranchPure
import Holant.ResidueTerminalVisitSourceSlot
import Holant.ResidueTerminalVisitTargetSlot
import Holant.ResidueTerminalVisitRowGauge
import Holant.MachineRouteReindexedPairCut
import Holant.ResidueTerminalVisitAnyPositions

/-! The data used to construct a pure numerical key, retained together
with the physical row, selected slice and product gauge. -/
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

/-- The equations for both port gauges, including the padding and the
identification of the two physical slot matrices. -/
def PhysicalGaugeSpec (z : Z) (row : (W z).LabelsAt (site z))
    (labels : (heads.visitPhysicalRows (q z) row).val = (q z).labels)
    (U Uinv : ∀ k : Axis (D := D) t,Matrix (Letter (D := D) t k) (Letter (D := D) t k) (Ω (root z))) :
    Prop :=
  ∃ (localc : Holant.Oracle.Modular.ports (G (root z)) (site z) → Ω (root z))
      (A B : ∀ r : Holant.Oracle.Modular.ports (G (root z)) (site z),∀ s : ((W z).item ⟨site z,r⟩).L.I,
        Matrix (((W z).item ⟨site z,r⟩).L.T (row r) s)
          (((W z).item ⟨site z,r⟩).L.T (row r) s) (Ω (root z))),
    (∀ r,localc r ≠ 0) ∧ (∀ r s,A r s * B r s = 1) ∧ (∀ r s,B r s * A r s = 1) ∧
    (∀ r,heads.physicalPortSearchedV joint (root z) (site z) row r (large (root z)) *
      heads.physicalPortMaskU (root z) (site z) row r = localc r • Weyl.kron (A r)) ∧
    (∀ r,heads.physicalPortMaskV (root z) (site z) row r *
      heads.physicalPortSearchedU joint (root z) (site z) row r (large (root z)) =
        (localc r)⁻¹ • Weyl.kron (B r)) ∧
    (∀ r s,stack (heads.physicalPortSearchedU joint (root z) (site z) row r (large (root z)))
        (heads.physicalPortSearchedV joint (root z) (site z) row r (large (root z))) *
        slotEmbedding (K := Ω (root z)) (A := ((W z).item ⟨site z,r⟩).L.T (row r)) s =
      (stack (heads.physicalPortMaskU (root z) (site z) row r)
          (heads.physicalPortMaskV (root z) (site z) row r) *
        slotEmbedding (K := Ω (root z)) (A := ((W z).item ⟨site z,r⟩).L.T (row r)) s) * stack (B r s) (A r s) ∧
      slotReadback (K := Ω (root z)) (A := ((W z).item ⟨site z,r⟩).L.T (row r)) s *
        stack (heads.physicalPortSearchedV joint (root z) (site z) row r (large (root z)))
          (heads.physicalPortSearchedU joint (root z) (site z) row r (large (root z))) =
      stack (A r s) (B r s) *
        (slotReadback (K := Ω (root z)) (A := ((W z).item ⟨site z,r⟩).L.T (row r)) s *
          stack (heads.physicalPortMaskV (root z) (site z) row r)
            (heads.physicalPortMaskU (root z) (site z) row r))) ∧
    (∀ r s,U (physicalAxis heads joint t z.val r s) =
      (if dual (Many.ends (G (root z))) (site z) r then (B r s)ᵀ else A r s).submatrix
        (physicalAxisLetter heads joint t z.val row labels (large (root z)) ⟨r,s⟩).symm
        (physicalAxisLetter heads joint t z.val row labels (large (root z)) ⟨r,s⟩).symm) ∧
    (∀ r s,Uinv (physicalAxis heads joint t z.val r s) =
      (if dual (Many.ends (G (root z))) (site z) r then (A r s)ᵀ else B r s).submatrix
        (physicalAxisLetter heads joint t z.val row labels (large (root z)) ⟨r,s⟩).symm
        (physicalAxisLetter heads joint t z.val row labels (large (root z)) ⟨r,s⟩).symm)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
