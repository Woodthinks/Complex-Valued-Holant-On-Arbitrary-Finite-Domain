import Holant.MachineFibreMaskLocal
import Holant.ResidueTerminalPortRouteFrames
import Holant.MachineFibreFrameLaw

/-! The mask at a site is the readout of a single physical wire frame.
The same slot has the trace test for either endpoint orientation. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Many.Restart Pauli Pauli.Sites.Selection Change
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open Pauli.Sites.Selection.Plan.Viewed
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
  (x : X)

local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed


local notation "sheet" => (fun _ : Fin (G x).edges => Equiv.refl Unit)
variable {f : Channel.Filtration.Physical.Input ℂ D (ports (G x))}
  (o : Unit → ∀ v,Occupied (model x).model.scan.Selection f v)
  (hc : ∀ q e, ((model x).model.placement.viewed.branchNetwork f).label e true
      (o q (((model x).model.placement.viewed.branchNetwork f).site e true)) =
    ((model x).model.placement.viewed.branchNetwork f).label e false
      (o q (((model x).model.placement.viewed.branchNetwork f).site e false)))

local notation "pin₀" => ((B).axisPin sheet)
local notation "read₀" => ((B).axisRead sheet o hc)
local notation "maskU₀" => ((B).axisMaskU o (model x).gauge)
local notation "maskV₀" => ((B).axisMaskV o (model x).gauge)
local notation "row₀" => (fun v => (o () v).val)

omit [∀ x,Fintype (J x)] [∀ x,CharP (J x) (p x)] in
theorem physical_mask_law (v : Fin (G x).vertices) (a : (W).LabelsAt v) (i : (W).Positions v)
    (large : d < p x) :
    (heads.physicalPortMaskRouteSlot x v a i.1 i.2 large).TraceLaw :=
  frameRouteSlot_traceLaw (heads.physicalPortMaskU x v a i.1)
    (heads.physicalPortMaskV x v a i.1) (recode_frame_inverse (heads.physicalPortMask_inverse x v a i.1))
    i.2 (Along.rest_unit_of_embedding (PartialGrid.slot ((B).loc ⟨v,i.1⟩) (a i.1)) i.2 large)
    large (PartialGrid.slot ((B).loc ⟨v,i.1⟩) (a i.1))

omit [∀ x,Fintype (J x)] [∀ x,CharP (J x) (p x)] in
set_option maxHeartbeats 160000 in
theorem booked_mask_level (v : Fin (G x).vertices) (i : (W).Positions v)
    (large : d < p x) :
    let w := (pin₀ ⟨((),v),i⟩).1
    let l := read₀ ((),v) i
    let t := l.prodCongr l
    let mask := heads.physicalPortMaskRouteSlot x v (row₀ v) i.1 i.2 large
    (maskU₀ w).submatrix id t = mask.U ∧
      (maskV₀ w).submatrix t id = mask.V :=
  (B).axisMask_local sheet o hc (model x).gauge ((),v) i
    (heads.physicalPortMaskU x v (row₀ v) i.1) (heads.physicalPortMaskV x v (row₀ v) i.1)
    (heads.physical_mask_frame_factors x v (row₀ v) i.1)

end Holant.Oracle.Modular.TerminalProjectors
