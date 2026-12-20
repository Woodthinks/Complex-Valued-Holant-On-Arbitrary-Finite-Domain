import Holant.ScalarCoverPacketPull
import Holant.ScalarCoverPointSearch
import Holant.MachineFibreShapePacket

/-! Reading the actual selected packet, with its index unchanged. -/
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


local notation "state₀" => (⟨place₀,(j₀).property⟩ :
  JointFrame.Book.Active (fun w => heads.P w (j₀).val))
local notation "u₀" => (((joint.books (j₀).val).U (state₀)).map (map₀))
local notation "v₀" => (((joint.books (j₀).val).V (state₀)).map (map₀))

theorem selectedPacket_pull (t : (source₀).L.I) {n : ℕ}
    (spin : (here₀) t ≃ Fin n)
    (ordinal : ∀ z,(spin z).val = ((letter₁) t z).val)
    (Q : Relay.Label D (J x)) (R : Relay.Label (Fin n) (Ω x))
    (e₁ : Fin n ≃ ShapeLetter (shape₀) ((number₀) t))
    (digits : ∀ z,(e₁ z).val = z.val)
    (measured : R = ((joint.selectedPacket (place₀) (j₀).val (j₀).property
      ((number₀) t) Q).submatrix (e₁.prodCongr e₁) (e₁.prodCongr e₁)).map (map₀)) :
    let searched := heads.physicalPortSearchedRouteSlot joint x v a i t square
    R.submatrix (spin.prodCongr spin) (spin.prodCongr spin) =
      searched.V * Q.map (map₀) * searched.U := by
  have eq (z : (here₀) t) : e₁ (spin z) = (letter₁) t z :=
    Fin.ext ((digits (spin z)).trans (ordinal z))
  have pair : (e₁.prodCongr e₁) ∘ (spin.prodCongr spin) =
      ⇑(((letter₁) t).prodCongr ((letter₁) t)) := by
    funext ⟨a,b⟩
    exact Prod.ext (eq a) (eq b)
  let M := joint.selectedPacket (place₀) (j₀).val (j₀).property ((number₀) t) Q
  have re : R = (M.map (map₀)).submatrix (e₁.prodCongr e₁) (e₁.prodCongr e₁) := measured
  rw [re,Matrix.submatrix_submatrix,pair]
  let _ (u : Fin d) : Nonempty (ShapeLetter (shape₀) u) :=
    ⟨⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩
  refine (congrArg (fun A : Relay.Label (ShapeLetter (shape₀) ((number₀) t)) (Ω x) =>
    A.submatrix (((letter₁) t).prodCongr ((letter₁) t)) (((letter₁) t).prodCongr ((letter₁) t)))
    (packet_pull_map (A:=ShapeLetter (shape₀)) (map₀) ((number₀) t)
      ((joint.books (j₀).val).U (state₀)) ((joint.books (j₀).val).V (state₀)) Q)).trans ?_
  exact pull_head_label (number₀) (letter₁) (digits₀)
    (heads.pointLetter_coordinates joint x v a i square)
    (heads.pointLetter_padding joint x v a i square) (u₀) (v₀) t (Q.map (map₀))

end Holant.Oracle.Modular.TerminalProjectors
