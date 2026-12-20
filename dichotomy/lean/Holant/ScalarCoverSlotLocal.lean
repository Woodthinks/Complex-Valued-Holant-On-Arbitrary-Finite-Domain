import Holant.ScalarCoverSlotField
import Holant.ScalarCoverPointSearch
import Holant.ResidueTerminalPortRouteFrames

/-! Match both slot maps on a local incidence with their fixed
head matrix, in the exact ordinals of the selected letter. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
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

variable (square : (Fintype.card D)^2 < p x)
local notation "shapeEq" => (heads.selectedShape_eq_geometric joint (place₀) (j₀) square)
local notation "bound₀" => (heads.geometricSlot_le (place₀) (j₀))
local notation "letter₁" => (heads.pointLetter joint x v a i square)


local notation "digits₀" => (heads.physicalPortDigits joint x v a i square)


open Channel.Filtration.ReplayOp
local notation "state₀" => (⟨place₀,(j₀).property⟩ : JointFrame.Book.Active
  (fun w => heads.P w (j₀).val))
local notation "loc₀" => (PartialGrid.slot ((model x).model.placement.plan.loc (place₀).2) (tag₀))

set_option maxHeartbeats 600000 in
theorem pointSlot_hit (t : (source₀).L.I) (large : d < p x)
    (r s : (here₀) t × (here₀) t) :
    let current := heads.physicalPortSearchedRouteSlot joint x v a i t square
    let old := heads.physicalPortMaskRouteSlot x v a i t large
    let e := (letter₁) t
    heads.slotAtNumber joint (place₀) ((number₀) t) (j₀)
      ((e r.1).val,(e r.2).val) ((e s.1).val,(e s.2).val) =
      (current.V * old.U) r s := by
  let _ (u : Fin d) : Nonempty (ShapeLetter (shape₀) u) :=
    ⟨⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩
  let U : Matrix D (JointFrame.Word (there₀)) (Ω x) :=
    ((model x).gauge (place₀).2).val * inc (Ω x) (loc₀)
  let V : Matrix (JointFrame.Word (there₀)) D (Ω x) :=
    (inc (Ω x) (loc₀))ᵀ * ((model x).gauge (place₀).2).inv
  let X₁ : Matrix D (JointFrame.Word (ShapeLetter shape₀)) (Ω x) :=
    ((joint.books (j₀).val).U (state₀)).map (map₀)
  let Y₁ : Matrix (JointFrame.Word (ShapeLetter shape₀)) D (Ω x) :=
    ((joint.books (j₀).val).V (state₀)).map (map₀)
  have pad : ∀ z : (target₀).L.I,(∀ r,(axis₀).toEmbedding r ≠ z) → Subsingleton ((there₀) z) := by
    intro z outside
    obtain ⟨r,hr⟩ := (axis₀).surjective z
    exact False.elim (outside r hr)
  have old := slotWord_at_head (A:=(here₀)) («B»:=(there₀)) (axis₀).toEmbedding (cell₀) (words₀)
    (heads.portWords_reads x v i (a i)) pad U V t
  have current := slotWord_at_head (A:=(here₀)) («B»:=ShapeLetter (shape₀)) (number₀)
    (letter₁) (digits₀) (heads.pointLetter_coordinates joint x v a i square)
    (heads.pointLetter_padding joint x v a i square) X₁ Y₁ t
  let newSlot := slotReadback (A:=ShapeLetter (shape₀)) (K:=Ω x) ((number₀) t) * stack Y₁ X₁
  let oldSlot := stack U V * slotEmbedding (A:=(there₀)) (K:=Ω x) ((axis₀) t)
  let digit := fun y : (there₀) ((axis₀) t) => (Fintype.equivFin _ y).val
  have compare := slotArray_submatrix Fin.val digit newSlot oldSlot Fin.val_injective
    (fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)) ((letter₁) t) ((cell₀) t)
    (fun y => ((letter₁) t y).val) (fun _ => rfl)
    (heads.pointLetter_ordinal joint x v a i square t) r s
  have entry := congrArg₂ (fun P : Matrix ((here₀) t × (here₀) t) (D × D) (Ω x) =>
    fun R : Matrix (D × D) ((here₀) t × (here₀) t) (Ω x) => (P * R) r s) current.2 old.1
  exact (congrArg (fun f => f (((letter₁) t r.1).val,((letter₁) t r.2).val)
    (((letter₁) t s.1).val,((letter₁) t s.2).val))
    (heads.slotAtNumber_apply joint (place₀) (j₀) ((axis₀) t))).trans (compare.trans entry)

end Holant.Oracle.Modular.TerminalProjectors
