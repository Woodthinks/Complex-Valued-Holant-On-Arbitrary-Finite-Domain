import Holant.ScalarCoverBookedRegisterSpin

/-! The unregistered tips use the cardinalities of their physical wires. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

private theorem pairAddress_degree {D : Type} {d : Data D} {a : ℕ}
    (L : Data.PhysicalLayout d a) (v : Fin d.nodes.entries.length)
    (j : Fin (L.pureArity v)) (b : Bool) {tip : Data.FormalEnd d a}
    (id : tip = L.pairEnd v j b) :
    L.degree tip.1 = L.pureDegree (L.pureAddress v j b).1 := by
  have wire : (L.pureBook.order.symm (L.pureAddress v j b).1).val = (L.pairEnd v j b).1 :=
    congrArg Subtype.val (L.pureBook.order.symm_apply_apply
      ⟨(L.pairEnd v j b).1,L.pairEnd_pure v j b⟩)
  have endpoint := congrArg Prod.fst id
  exact congrArg L.degree (endpoint.trans wire.symm)

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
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

local notation "sheet" => (fun _ : Fin (G x).edges => Equiv.refl Unit)
local notation "W" => (model x).model.scan.Selection
local notation "B" => (model x).model.placement.viewed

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
local notation "tip₀" => (siteEnd (model:=model) x (site₀))
local notation "block₀" => (s.blocks (u₀))

local notation "pp" => (heads.bookedPurePortOrder joint book choice live x large occupied s v)
local notation "row₀" => ((W).Row (site₀) (s.occupation () (site₀)).val)

local notation "pSpin" => (fun b j => Fin ((lo).pureDegree ((lo).pureAddress v j b).1))
local notation "pureTip" => (fun j b => (block₀).ready.tip ((pp).index j).val
  (Data.PhysicalLayout.turn ((pp).first j) b))

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)
include square in
theorem booked_position_width (i : (W).Positions (site₀)) :
    Fintype.card ((row₀) i) = (lo).degree ((tip₀) i).1 :=
  (Fintype.card_congr ((B).axisRead (sheet) s.occupation s.compatible (u₀) i)).trans
    (heads.booked_axis_degree joint book choice live x large occupied s square
      ((B).axisPin (sheet) ⟨(u₀),i⟩).1)

include square in
theorem bookedPureSpin_width (j : Fin ((lo).pureArity v)) (b : Bool) :
    Fintype.card ((row₀) ((pureTip) j b)) = (lo).pureDegree ((lo).pureAddress v j b).1 := by
  exact (heads.booked_position_width joint book choice live x large occupied s v square
    ((pureTip) j b)).trans (pairAddress_degree (lo) v j b ((pp).ends j b))

def bookedPureSpin (j : Fin ((lo).pureArity v)) (b : Bool) :
    (row₀) ((pureTip) j b) ≃ (pSpin) b j :=
  Fintype.equivFinOfCardEq
    (heads.bookedPureSpin_width joint book choice live x large occupied s v square j b)

end Holant.Oracle.Modular.TerminalProjectors
