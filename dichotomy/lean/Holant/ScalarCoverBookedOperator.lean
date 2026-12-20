import Holant.ScalarCoverTileOperator
import Holant.ScalarCoverBookedTile

/-! The native retained observable, reindexed in the physical layout,
acts on the exact register row used by the terminal comparison. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (book : ∀ x,NormalBook (model x).model)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

local notation "W" => (model x).model.scan.Selection

variable (large : ∀ x,Fintype.card D < p x)
  (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
    (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
  (s : heads.BookedSector book choice live x)

local notation "input" => (heads.bookInput book)
local notation "flat" => (heads.bookInput_flat book)
local notation "lo" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied x).layout

variable (v : Fin (((terminalData T G ρ e i₀ z) x).nodes.entries.length))

local notation "site₀" => ((S x).nodes.order.symm v)
local notation "u₀" => (((),(site₀)) : Unit × Fin (G x).vertices)
local notation "keep₀" => (retained s.occupation (u₀))

local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)
local notation "row₀" => ((W).Row (site₀) (s.occupation () (site₀)).val)

local notation "rSpin" => (fun j => Fin ((lo).regDegree ((lo).regAddress v j).1))

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl
local notation "rs" => (heads.bookedRegSpin joint book choice live x large occupied s v square)
local notation "ν₀" => (model x).model.place

local notation "rowValue" => (heads.bookedRegisterRow joint book choice live x large occupied s v square)

local notation "regSource" => (Ready.Retained.registerSource (rr).index (rs))
local notation "regKet" => ((ν₀).reduce ∘ s.entries.reg (u₀))
variable (O : ∀ i : (retained s.occupation (((),(((terminalData T G ρ e i₀ z) x).nodes.order.symm v)) : Unit × Fin (G x).vertices)),Matrix ((((model x).model.scan.Selection).Row (((terminalData T G ρ e i₀ z) x).nodes.order.symm v) (s.occupation () (((terminalData T G ρ e i₀ z) x).nodes.order.symm v)).val) i.val) ((((model x).model.scan.Selection).Row (((terminalData T G ρ e i₀ z) x).nodes.order.symm v) (s.occupation () (((terminalData T G ρ e i₀ z) x).nodes.order.symm v)).val) i.val) (Ω x))

def bookedOperator (j : Fin ((lo).regArity v)) : Matrix ((rSpin) j) ((rSpin) j) (Ω x) :=
  Ready.Retained.registerOperator (rr).index (rs) O j

local notation "labeled" => (heads.bookedOperator joint book choice live x large occupied s v square O)

theorem bookedOperator_apply (j : Fin ((lo).regArity v)) :
    (labeled) j = (O ((rr).index j)).submatrix ((rs) j).symm ((rs) j).symm := rfl

theorem bookedOperator_mulVec :
    Weyl.kron (labeled) *ᵥ (rowValue) =
      (Weyl.kron O *ᵥ (regKet)) ∘ (regSource) :=
  Ready.Retained.registerOperator_mulVec (rr).index (rs) O (regKet)

theorem bookedOperator_sample (g : Slice (row₀) (keep₀) → Ω x) :
    (g ∘ (regSource)) ⬝ᵥ (Weyl.kron (labeled) *ᵥ (rowValue)) =
      g ⬝ᵥ (Weyl.kron O *ᵥ (regKet)) :=
  Ready.Retained.registerOperator_sample (rr).index (rs) O (regKet) g

end Holant.Oracle.Modular.TerminalProjectors
