import Holant.ScalarCoverPointPort
import Holant.ResidueTerminalShapeAgreement
import Holant.MachineTerminalPaddedWord

/-! The numerical joint letter at a relabelled real slot. Its value
is the original cell's finite ordinal in the geometric head. -/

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

variable (square : (Fintype.card D)^2 < p x)
local notation "shapeEq" => (heads.selectedShape_eq_geometric joint (place₀) (j₀) square)
local notation "bound₀" => (heads.geometricSlot_le (place₀) (j₀))

def pointLetter (t : (source₀).L.I) :
    (here₀) t ≃ ShapeLetter (shape₀) ((number₀) t) :=
  ((cell₀) t).trans
    ((paddedLetter (slot₀) (bound₀) ((axis₀) t)).trans
      (finCongr (congrArg (fun s : Shape (Fin d) d => max 1 (s ((number₀) t)).val) (shapeEq).symm)))

local notation "letter₁" => (heads.pointLetter joint x v a i square)

omit [∀ x,Fintype (J x)] in
theorem pointLetter_ordinal (t : (source₀).L.I) (z : (here₀) t) :
    ((letter₁) t z).val =
      (@Fintype.equivFin _ ((target₀).L.dim (tag₀) ((axis₀) t)) ((cell₀) t z)).val :=
  rfl

omit [∀ x,Fintype (J x)] in
theorem pointLetter_native (t : (source₀).L.I) (z : (here₀) t) :
    ((letter₁) t z).val =
      (@Fintype.equivFin _ ((target₀).L.dim ((rename₀).block (a i)) ((axis₀) t))
        ((rename₀).cell (a i) t z)).val :=
  heads.portCell_digit x v i (a i) t z

omit [∀ x,Fintype (J x)] in
include square in
theorem pointLetter_padding (k : Fin d) (absent : ∀ t,(number₀) t ≠ k) :
    Subsingleton (ShapeLetter (shape₀) k) := by
  have missing : ∀ t,(slot₀) t ≠ k := by
    intro t eq
    obtain ⟨r,rfl⟩ := (axis₀).surjective t
    exact absent r eq
  have zero : ((shape₀) k).val = 0 :=
    (congrArg (fun s : Shape (Fin d) d => (s k).val) (shapeEq)).trans
      (heads.geometricShape_absent (place₀) (j₀) k missing)
  unfold ShapeLetter
  rw [zero]
  change Subsingleton (Fin 1)
  infer_instance

end Holant.Oracle.Modular.TerminalProjectors
