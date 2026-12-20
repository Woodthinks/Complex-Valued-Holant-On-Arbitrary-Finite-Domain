import Holant.ScalarCoverVertexPoint
import Holant.ScalarCoverVertexSearch
import Holant.ScalarCoverSiteGauge

/-! A local packet in the searched chart fixes the conjugated matrix
on a retained incidence. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

private theorem slot_inverse_change {Y k : Type} [Field k] [dec : DecidableEq Y]
    {M : Matrix (Y × Y) (Y × Y) k}
    (inv : let _ : DecidableEq Y := fun a b => Classical.propDecidable (a = b)
           M = 1) : M = 1 := by
  have same : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dec
  exact inv

open UniformNormalMenus
variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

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
local notation "shape₀" => (joint.selectedShape (place₀) (j₀).val (j₀).property)
local notation "map₀" => ((θ x).toRingHom)

open Channel.Filtration.ReplayOp
local notation "n₀" => ((model x).model)
local notation "phase₀" => ((n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase)
local notation "actual₀" => (headAt (pin) (place₀).2)
local notation "point₀" => (fun t : (source₀).L.I =>
  (⟨(actual₀),(tag₀),(axis₀) t⟩ : (W).Point))

variable (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)

variable (square : (Fintype.card D)^2 < p x)
local notation "letter₁" => (heads.pointLetter joint x v a i square)
local notation "row₀" => ((W).Row v a)
local notation "matrices₀" => (∀ t : (W).Positions v,Matrix ((row₀) t) ((row₀) t) (Ω x))

theorem portLetter_aligned (t : (source₀).L.I) (large : d < p x)
    (active : (W).hit (phase₀) ((point₀) t))
    (direct : ((pin) ⟨v,i⟩).2 = false) {Q : Relay.Label D (J x)}
    (read : heads.pointHolds (place₀) ((number₀) t) (j₀)
      (heads.axisLabel x pop u ((place₀).2,(number₀) t) (j₀).val) Q)
    {m : ℕ} (old new : (here₀) t ≃ Fin m)
    (ordinal : ∀ z,(new z).val = ((letter₁) t z).val)
    (R : Relay.Label (Fin m) (Ω x))
    (e₁ : Fin m ≃ ShapeLetter (shape₀) ((number₀) t))
    (digits : ∀ z,(e₁ z).val = z.val)
    (measured : R = ((joint.selectedPacket (place₀) (j₀).val (j₀).property
      ((number₀) t) Q).submatrix (e₁.prodCongr e₁) (e₁.prodCongr e₁)).map (map₀))
    (H L₁ : (matrices₀)) (undo : L₁ ⟨i,t⟩ * H ⟨i,t⟩ = 1)
    (slots : heads.siteSlotRead joint x v a square H L₁) :
    let U := (heads.portLetter x v i (a i) pop u t large).map (n₀).place.reduce
    let M := (H ⟨i,t⟩).submatrix new.symm old.symm * U.submatrix old.symm old.symm *
      (L₁ ⟨i,t⟩).submatrix old.symm new.symm
    R *ᵥ flat M = flat M := by
  let native := heads.physicalPortMaskRouteSlot x v a i t large
  let searched := heads.physicalPortSearchedRouteSlot joint x v a i t square
  refine Exists.elim (heads.portLetter_point x v a i pop u t large active direct read) fun P data => ?_
  have target := heads.selectedPacket_pull joint x v a i square t new ordinal Q R e₁ digits measured
  rw [data.1] at target
  have h := slots i t
  have side : dual (pin) v i = false := direct
  simp only [side,Bool.false_eq_true,ite_false] at h
  exact fixed_slot old new (H ⟨i,t⟩) (L₁ ⟨i,t⟩) undo native.U searched.U native.V searched.V
    (@slot_inverse_change ((here₀) t) (Ω x) _ (((W).grids v i).eq (a i) t)
      (native.V * native.U) native.inverse) h.1 h.2 P R target _ data.2

end Holant.Oracle.Modular.TerminalProjectors
