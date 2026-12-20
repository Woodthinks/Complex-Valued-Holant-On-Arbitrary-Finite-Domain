import Holant.MachineRegisteredTrialReadDigit
import Holant.MachineRegisteredTrialPadded
import Holant.MachineFibreSeedPhysicalCoordinates
import Holant.MachineFibreSeedBond
import Holant.ResidueTerminalRowProductGauge

/-! The slot digit determined by the physical port coordinates. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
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
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace SeedBranch
open VisitBranch (Axis Letter Config slotShape ports portCollect portCollect_read flattenDigits)
variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
local notation "B" => (model root).model.placement.viewed
local notation "pin" => (Many.ends (G root))

variable (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : (Fintype.card D) ^ 2 < p ((q.val.val.val).origin))



omit [(x : X) → Fintype (J x)] in
theorem physical_branch_digit (word : Pauli.Change.Config ((W).Row v a))
    (i : Holant.Oracle.Modular.ports (G root) v) :
    (Equiv.cast (congrArg ShapeWord (physical_shape_at_port heads joint t q a labels large i))).symm
      (fun k => physicalRowEquiv heads joint t q a labels large word (portIndex heads joint t q i,k)) =
      heads.physicalPortDigits joint root v a i large (Slot.Array.group ((W).grids v) a word i) := by
  have read : (fun k => physicalRowEquiv heads joint t q a labels large word
        (portIndex heads joint t q i,k)) =
      Equiv.cast (congrArg ShapeWord (physical_shape_at_port heads joint t q a labels large i))
        (heads.physicalRowDigits joint root v a large word i) := by
    exact portCollect_read (fun u => ShapeWord (slotShape (D := D) t u)) (portEquiv heads joint t q)
      (fun j => Equiv.cast (congrArg ShapeWord (physical_shape_at_port heads joint t q a labels large j))
        (heads.physicalRowDigits joint root v a large word j)) i


  let e₁ := Equiv.cast (congrArg ShapeWord (physical_shape_at_port heads joint t q a labels large i))
  have h : e₁.symm (fun k => physicalRowEquiv heads joint t q a labels large word
      (portIndex heads joint t q i,k)) = heads.physicalRowDigits joint root v a large word i :=
    e₁.symm_apply_eq.mpr read
  exact h.trans (heads.physical_row_digit joint root v a i large word)

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
