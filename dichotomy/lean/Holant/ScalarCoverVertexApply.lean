import Holant.ScalarCoverVertexRegister
import Holant.ScalarCoverVertexOrder
import Holant.ScalarCoverVertexNative

/-! Removing the pure positions and ordering the retained axes gives
the actual native register used by the comparison tile. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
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

variable (v : Fin (((terminalData T G ρ e i₀ z) x).nodes.entries.length))

local notation "site₀" => ((S x).nodes.order.symm v)
local notation "u₀" => (((),(site₀)) : Unit × Fin (G x).vertices)
local notation "keep₀" => (retained s.occupation (u₀))

local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl
local notation "rs" => (heads.bookedRegSpin joint book choice live x large occupied s v square)
local notation "ν₀" => (model x).model.place

local notation "labels₀" => (s.occupation () (site₀)).val

variable (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)

local notation "U₀" => (fun t : (W).Positions (site₀) =>
  heads.portLetter x (site₀) t.1 ((labels₀) t.1) pop u t.2 (large x))
local notation "R₀" => (fun t : (keep₀) => ((U₀) t.val).map (ν₀).reduce)
local notation "move₀" => heads.bookedOperator joint book choice live x large occupied s v square (R₀)

local notation "rowValue" => (heads.bookedRegisterRow joint book choice live x large occupied s v square)

theorem booked_eigenvalue (idle : ∀ t,t ∉ (keep₀) → (U₀) t = 1) (c : Ω x) :
    let f := (ν₀).reduce ∘ (book x).bookLift (site₀) (s.occupation () (site₀))
    (Weyl.liftedTensor (U₀)).map (ν₀).reduce *ᵥ f = c • f ↔
      Weyl.kron (move₀) *ᵥ (rowValue) = c • (rowValue) := by
  exact (s.native_eigenvalue (u₀) (U₀) idle c).trans
    (Ready.Retained.registerOperator_eigen (rr).index (rs) (R₀)
      ((ν₀).reduce ∘ s.entries.reg (u₀)) c)

end Holant.Oracle.Modular.TerminalProjectors
