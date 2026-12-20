import Holant.ScalarCoverPointHolds
import Holant.ScalarCoverPointPort
import Holant.ScalarCoverSlotReindex
import Holant.ResidueTerminalPortRouteFrames

/-! Insert a marked physical projector on its local axis and compare it
to the selected head in the common ambient basis. No support or unit
hypothesis beyond reachability and the actual read is required. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (x : X)

local notation "pin" => Many.ends (G x)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed

variable (v : Fin (G x).vertices)


open Channel Channel.Filtration.Physical Channel.Filtration.Controlled
open Oracle.Chart.JointFrame Oracle.Chart.Transfer Oracle.Chart.Weyl Pauli.Change

variable [∀ u,CharP (Ω u) (p u)] (a : (model x).model.scan.Selection.LabelsAt v) (i : ports (G x) v)
local notation "place₀" => (localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x v i)
local notation "rename₀" => ((B).rename ⟨v,i⟩)
local notation "source₀" => ((W).item ⟨v,i⟩)
local notation "target₀" => ((terminalHead model (place₀)).U)
local notation "j₀" => (heads.localBlockEquiv x v i (a i))
local notation "tag₀" => (heads.tag (place₀) (j₀))
local notation "axis₀" => (show (source₀).L.I ≃ (target₀).L.I from (rename₀).axis)
local notation "slot₀" => (heads.numberedSlots (place₀))
local notation "number₀" => ((axis₀).toEmbedding.trans (slot₀))
local notation "here₀" => ((source₀).L.T (a i))
local notation "there₀" => ((target₀).L.T (tag₀))
local notation "cell₀" => (heads.portCell x v i (a i))
local notation "words₀" => (heads.portWords x v i (a i))
local notation "shape₀" => (joint.selectedShape (place₀) (j₀).val (j₀).property)
local notation "map₀" => ((θ x).toRingHom)



open Channel.Filtration.ReplayOp
local notation "n₀" => ((model x).model)
local notation "phase₀" => ((n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase)
local notation "actual₀" => (headAt (pin) (place₀).2)
local notation "point₀" => (fun t : (source₀).L.I =>
  (⟨(actual₀),(tag₀),(axis₀) t⟩ : (W).Point))
local notation "physicalCount" => (fun t : (source₀).L.I =>
  heads.pointCount x (place₀).2 ((number₀) t) (j₀).val)


omit [∀ x,Fintype (J x)] [∀ x,CharP (J x) (p x)] in
theorem pointHolds_mask (t : (source₀).L.I) (large : d < p x)
    (marked : (W).witnessed ((point₀) t)) (active : (W).hit (phase₀) ((point₀) t))
    (r : Fin ((physicalCount) t)) {Q : Relay.Label D (J x)}
    (read : heads.pointHolds (place₀) ((number₀) t) (j₀) r Q)
    (R : Relay.Label ((here₀) t) (Ω x))
    (along : Along (n₀).place ((n₀).placement.rowRegister ((point₀) t) marked
        (Fin.cast (heads.pointCount_at (place₀) (j₀) ((axis₀) t) marked active) r))
      (R.submatrix (((cell₀) t).prodCongr ((cell₀) t)).symm (((cell₀) t).prodCongr ((cell₀) t)).symm)) :
    let native := heads.physicalPortMaskRouteSlot x v a i t large
    Q.map (map₀) = native.U * R * native.V := by
  let E : Matrix D (JointFrame.Word (there₀)) (Ω x) :=
    inc (Ω x) (PartialGrid.slot ((n₀).placement.plan.loc (place₀).2) (tag₀))
  let U := ((model x).gauge (place₀).2).val * E
  let V := Eᵀ * ((model x).gauge (place₀).2).inv
  have full := heads.pointHolds_at (place₀) (j₀) ((axis₀) t) marked active large r read _ along
  have padding : ∀ z : (target₀).L.I,(∀ r,(axis₀).toEmbedding r ≠ z) → Subsingleton ((there₀) z) := by
    intro z outside
    obtain ⟨r,hr⟩ := (axis₀).surjective z
    exact False.elim (outside r hr)
  have eq := insert_head_label (A:=(here₀)) («B»:=(there₀)) (axis₀).toEmbedding (cell₀) (words₀)
    (heads.portWords_reads x v i (a i)) padding U V t R
  exact full.trans eq

end Holant.Oracle.Modular.TerminalProjectors
