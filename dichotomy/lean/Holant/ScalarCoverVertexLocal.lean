import Holant.ScalarCoverVertexRead
import Holant.ScalarCoverVertexPort
import Holant.ScalarCoverVertexTable
import Holant.ScalarCoverSlotOrdinal

/-! Port orientations and paired inverses in the numbered register. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Change
open scoped Classical

open UniformNormalMenus
variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]

  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)


variable (x : X) (v : Fin (G x).vertices) (i : ports (G x) v)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed
local notation "place₀" => (localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x v i)
local notation "rename₀" => ((B).rename ⟨v,i⟩)
local notation "source₀" => ((W).item ⟨v,i⟩)
local notation "target₀" => ((terminalHead model (place₀)).U)
variable (j : ((model x).model.scan.Selection.item ⟨v,i⟩).J)
local notation "tag₀" => (heads.tag (place₀) (heads.localBlockEquiv x v i j))

local notation "n₀" => (model x).model
local notation "edge₀" => (Many.ends (G x) ⟨v,i⟩).1
local notation "side₀" => (Many.ends (G x) ⟨v,i⟩).2
local notation "port₀" => heads.localBlockEquiv x v i j
local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "phase₀" => (n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase
local notation "charts₀" => Pauli.Sites.Selection.packets (n₀).placement.charts
variable (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)
  (t : ((model x).model.scan.Selection.item ⟨v,i⟩).L.I)
local notation "axis₀" => (rename₀).axis t
local notation "num₀" => slotNumber (model:=model) (place₀) (axis₀)
local notation "label₀" => (heads.axisLabel x pop u (edge₀,num₀) (port₀).val)
local notation "global₀" => (⟨headAt (Many.ends (G x)) (edge₀),(tag₀),axis₀⟩ : (W).Point)
local notation "local₀" => (⟨⟨v,i⟩,j,t⟩ : (W).Point)

open Oracle.Chart.Weyl
open Channel Pauli.Change
variable {p : ℕ} [CharP (Ω x) p] (large : Fintype.card D < p)
local notation "wire₀" => heads.wireLetter x (edge₀) (port₀) (axis₀) pop u large
local notation "R₀" => (chosen (n₀).placement.slots (local₀)).val
local notation "letter₀" => (source₀).L.T j t
local notation "cell₀" => heads.portCell x v i j t

open Pauli.Sites.Selection.Plan.Viewed
variable {m : ℕ} (spin : ((model x).model.scan.Selection.item ⟨v,i⟩).L.T j t ≃ Fin m)
  (order : ∀ a,(spin a).val = (Fintype.equivFin _ a).val)
local notation "lookup₀" => heads.headLookup x (edge₀) (port₀) pop u large (num₀)
local notation "table₀" => (fun b : Bool => Matrix.of (fun a c : Fin m =>
  (lookup₀) b a.val c.val))
local notation "e₀" => spin.symm.trans (cell₀)

include order in
theorem portTable_data :
    (table₀) false * (table₀) true = 1 ∧
    (if (side₀) then ((table₀) true)ᵀ else (table₀) false) =
      ((heads.portLetter x v i j pop u t large).map (n₀).place.reduce).submatrix spin.symm spin.symm := by
  exact @tableOp_data (Ω x) ((target₀).L.T (tag₀) (axis₀)) (letter₀) _ (n₀).place
    ((target₀).L.dim (tag₀) (axis₀)) ((target₀).L.eq (tag₀) (axis₀)) ((source₀).L.dim j t)
    (wire₀) (side₀) (cell₀) (heads.portCell_heq x v i j t) m spin order
    (heads.wireLetter_undo x (edge₀) (port₀) (axis₀) pop u large)
    (lookup₀) (heads.headLookup_apply x (edge₀) (port₀) (axis₀) pop u large)

end Holant.Oracle.Modular.TerminalProjectors
