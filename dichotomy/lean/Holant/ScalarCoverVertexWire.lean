import Holant.ScalarCoverVertexUndo
import Holant.ScalarCoverVertexHead
import Holant.MachineRegisteredIncidenceGauge

/-! Wire-level normalization. The product of all scales is one because
an axis contributes its reciprocal at the reversed endpoint. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical MatrixOrder ComplexOrder
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

open UniformNormalMenus
variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D


open Data.TerminalLineAlphabet

variable (x : X) (c : (terminalData T G ρ e i₀ z x).C)
  (j : Cut.Used (heads.P ⟨x,c⟩)) (i : (terminalHead model ⟨x,c⟩).U.L.I)

local notation "n₀" => (model x).model
local notation "W" => (n₀).scan.Selection
local notation "grid₀" => (terminalHead model ⟨x,c⟩).U
local notation "tag₀" => heads.tag ⟨x,c⟩ j
local notation "num₀" => slotNumber (model:=model) ⟨x,c⟩ i
local notation "head₀" => headAt (Many.ends (G x)) c
local notation "point₀" => (⟨(head₀),(tag₀),i⟩ : (W).Point)
local notation "phase₀" => (n₀).scan.r.updated (n₀).scan.adjusted (n₀).phase
local notation "charts₀" => Pauli.Sites.Selection.packets (n₀).placement.charts



open Channel Pauli.Change
variable (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)
local notation "name₀" => (fun t => heads.pointNameEquiv x pop (c,t) (u (c,t)))
local notation "slots₀" => heads.numberedSlots ⟨x,c⟩

open Oracle.Chart.Weyl
variable {p : ℕ} [CharP (Ω x) p] (large : Fintype.card D < p)

def wireLetter :
    LetterLift (n₀).place ((grid₀).L.T (tag₀) i) :=
  Classical.choose (heads.headLetter_exists x c j i pop u large)

theorem wireLetter_spec :
    heads.HeadLetter x c j i pop u (heads.wireLetter x c j i pop u large) :=
  Classical.choose_spec (heads.headLetter_exists x c j i pop u large)

def wireScale : ℂˣ :=
  ∏ t : (grid₀).L.I,(heads.wireLetter x c j t pop u large).c

theorem wireLetter_undo :
    let H := heads.wireLetter x c j i pop u large
    H.V * H.U = 1 :=
  LetterLift.inverse_frame (ν:=(n₀).place) (D:=((grid₀).L.T (tag₀) i))
    (chosen (n₀).placement.slots (point₀)) (heads.headAction x c j i pop u)
    (heads.wireLetter_spec x c j i pop u large).1 (heads.headAction_unit x c j i pop u)

end Holant.Oracle.Modular.TerminalProjectors
