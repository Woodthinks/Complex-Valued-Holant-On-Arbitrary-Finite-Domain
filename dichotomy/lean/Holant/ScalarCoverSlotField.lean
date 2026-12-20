import Holant.ResidueTerminalGeometryShape
import Holant.ScalarCoverSlotArray
import Holant.ScalarCoverPointPull
import Holant.ScalarCoverPointPort

/-! A single matrix of scalar entries for both ends of every
registered physical slot. It depends only on the head and slot. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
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


open Channel Channel.Filtration.Physical Oracle.Chart.JointFrame Oracle.Chart.Transfer Oracle.Chart.Weyl
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq
variable (q : Data.HeadRequest (terminalData T G ρ e i₀ z)) (slot : Fin (Fintype.card D))
  (j : Cut.Used (heads.P q))
local notation "grid₀" => (terminalHead model q).U
local notation "frame₀" => (terminalFrame model q)
local notation "count₀" => (heads.pointCount q.1 q.2 slot j.val)
local notation "letter₀" => (ShapeLetter (joint.selectedShape q j.val j.property) slot)
local notation "state₀" => (⟨q,j.property⟩ : JointFrame.Book.Active (fun w => heads.P w j.val))


local notation "shape₀" => (joint.selectedShape q j.val j.property)
local notation "map₀" => ((θ q.1).toRingHom)
local notation "u₀" => (((joint.books j.val).U (state₀)).map (map₀))
local notation "v₀" => (((joint.books j.val).V (state₀)).map (map₀))


open Channel.Filtration.Controlled Channel.Filtration.ReplayOp
local notation "tag₀" => (heads.tag q j)
local notation "cells₀" => ((grid₀).L.T (tag₀))
local notation "loc₀" => (PartialGrid.slot ((model q.1).model.placement.plan.loc q.2) (tag₀))
local notation "a₀" => (((model q.1).gauge q.2).val * inc (Ω q.1) (loc₀))
local notation "b₀" => ((inc (Ω q.1) (loc₀))ᵀ * ((model q.1).gauge q.2).inv)
local notation "sourceSlot" => (heads.numberedSlots q)

def slotAtAxis (t : (grid₀).L.I) : ℕ × ℕ → ℕ × ℕ → Ω q.1 :=
  let oldU : Matrix D (JointFrame.Word cells₀) (Ω q.1) := (a₀)
  let oldV : Matrix (JointFrame.Word cells₀) D (Ω q.1) := (b₀)
  let newU : Matrix D (JointFrame.Word (ShapeLetter shape₀)) (Ω q.1) := (u₀)
  let newV : Matrix (JointFrame.Word (ShapeLetter shape₀)) D (Ω q.1) := (v₀)
  let old := stack oldU oldV * slotEmbedding (A:=cells₀) (K:=Ω q.1) t
  let current := slotReadback (A:=ShapeLetter shape₀) (K:=Ω q.1) ((sourceSlot) t) * stack newV newU
  slotArray Fin.val (fun z : (cells₀) t => (Fintype.equivFin _ z).val) (current * old)

def slotAtNumber : ℕ × ℕ → ℕ × ℕ → Ω q.1 :=
  if h : ∃ t,(sourceSlot) t = slot then heads.slotAtAxis joint q j h.choose else fun _ _ => 0

omit [∀ x,Fintype (J x)] in
theorem slotAtNumber_apply (t : (grid₀).L.I) :
    heads.slotAtNumber joint q ((sourceSlot) t) j = heads.slotAtAxis joint q j t := by
  unfold slotAtNumber
  split
  next h => exact congrArg (heads.slotAtAxis joint q j) ((sourceSlot).injective h.choose_spec)
  next h => exact False.elim (h ⟨t,rfl⟩)

end Holant.Oracle.Modular.TerminalProjectors
