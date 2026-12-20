import Holant.ResiduePhaseMaskFrame
import Holant.ResidueTerminalPortBase
import Holant.ResidueTerminalPortNativeAlong
import Holant.ResidueTerminalPortRouteFrames
import Holant.ClassicalRouteRawPointSlot
/-! Pointwise reading of a physical port in its ordinary replay frame,
before numbering the two external indices. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
  Oracle.Chart.JointFrame Oracle.Chart.Weyl Descent Many.Restart Pauli Pauli.Sites.Selection Change
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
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
local notation "pin" => (Many.ends (G x))

open Oracle.Transfer Pauli.Sites.Selection.Plan.Viewed

omit [(x : X) → Fintype (J x)] [∀ (x : X), CharP (J x) (p x)] in
theorem physical_slot_read (v : Fin (G x).vertices) (a : (W).LabelsAt v)
    (i : ports (G x) v) (t : ((W).item ⟨v,i⟩).L.I) (large : d < p x) :
    let q := (⟨v,i⟩ : Σ v,ports (G x) v)
    let c := (W).rawPointSlot ⟨q,a i,t⟩
    let s := (heads.physicalPortMaskRouteSlot x v a i t large).oriented (pin q).2
    let g := ((model x).playback.frame (model x).gauge q).routeSpin
    let F := ((model x).model.placement.slots q (a i) t).val
    ∃ r : ℂ,∃ hr : r ≠ 0,SlotLift.ReadsFrame (model x).model.place
      (c.rescale r hr) s g.1.matrixLift g.2.matrixLift F Fᴴ := by
  let q := (⟨v,i⟩ : Σ v,ports (G x) v)
  let e := PartialGrid.slot ((B).loc q) (a i)
  let g := (model x).gauge (edge pin v i)
  let P := (model x).playback
  let G₀ := (P.frame (model x).gauge q).routeSpin
  let X₀ := ((model x).model.placement.slots q (a i) t).val
  let c := (W).rawPointSlot ⟨q,a i,t⟩
  have unit := Along.rest_unit_of_embedding (K := Ω x) (A := ((W).item q).L.T (a i)) e t large
  obtain ⟨U,V⟩ := heads.physical_mask_frame_factors x v a i
  have selected := heads.physicalPortMask_inverse x v a i
  have first : G₀.2.U = if (pin q).2 then g.valᵀ else g.inv := by
    change (Physical.atVertex pin (model x).gauge v i).inv = _
    unfold Physical.atVertex Physical.dual
    change (if (pin q).2 then Triangular.flip g⁻¹ else g).inv = _
    split <;> rfl
  have last : G₀.2.V = if (pin q).2 then g.invᵀ else g.val := by
    change (Physical.atVertex pin (model x).gauge v i).val = _
    unfold Physical.atVertex Physical.dual
    change (if (pin q).2 then Triangular.flip g⁻¹ else g).val = _
    split <;> rfl
  refine oriented_slot_read g (heads.physicalBaseU x v a i)
    (heads.physicalPortMaskU x v a i) (heads.physicalPortMaskV x v a i)
    (recode_frame_inverse selected) U V t unit (pin q).2 G₀.2 first last c G₀.1 X₀ X₀ᴴ ?_ ?_
  · unfold c
    rw [rawPointSlot_U]
    exact (P.actual_port_book_slot_along q (a i) t unit).1
  · unfold c
    rw [rawPointSlot_V]
    exact (P.actual_port_book_slot_along q (a i) t unit).2

end Holant.Oracle.Modular.TerminalProjectors
