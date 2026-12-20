import Holant.KernelExact
import Holant.ExplicitApplication
import Holant.ScalarCoverBookedTarget
import Holant.ScalarCoverSlotCanonical

/-! The old registered carrier and the joint slot give the same
ordinal. This records all dependent transports on a physical edge. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

private theorem sameOrdinal {A B : Type} {x : A} {y : B} {fa : Fintype A} {fb : Fintype B}
    {m n : ℕ} (number : m = (@Fintype.equivFin B fb y).val) (cell : HEq y x)
    (registered : n = (@Fintype.equivFin A fa x).val) : m = n :=
  number.trans ((carrierOrdinal (fx:=fb) (fy:=fa) cell).trans registered.symm)

private theorem sameNumbering {A : Type} {n : ℕ} (left right : A ≃ Fin n)
    (read : ∀ z,(left z).val = (right z).val) : left = right :=
  Equiv.ext fun z => Fin.ext (read z)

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
local notation "num" => (terminalAxisNumber (model:=model) x)

variable (v : Fin (((terminalData T G ρ e i₀ z) x).nodes.entries.length))

local notation "site₀" => ((S x).nodes.order.symm v)
local notation "u₀" => (((),(site₀)) : Unit × Fin (G x).vertices)

local notation "support" => (heads.booked_register_range joint book choice live x large occupied s)
local notation "idx" => (s.registerIndex (lo) (num) (support))
local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)
local notation "row₀" => ((W).Row (site₀) (s.occupation () (site₀)).val)
local notation "ar" => ((model x).model.restart.aligned)
local notation "numbered" => ((B).numberedRetainedEnds (sheet) s.occupation s.compatible (ar) (idx))

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)
local notation "degree₀" => (heads.booked_register_degree joint book choice live x large occupied s square)

open Pauli.Change Oracle.Chart.Weyl
local notation "rs" => (heads.bookedRegSpin joint book choice live x large occupied s v square)

open Oracle.Chart.JointFrame
local notation "labels₀" => (s.occupation () (site₀)).val
local notation "rJoint" => (heads.bookedRegJointSpin joint book choice live x large occupied s v square)

theorem bookedRegSpin_ordinal (j : Fin ((lo).regArity v))
    (z₁ : (row₀) ((rr).index j).val) :
    ((rs) j z₁).val = (Fintype.equivFin _ z₁).val := by
  let t := (rr).index j
  let k := ((numbered) ⟨(u₀),t⟩).1
  let eq := congrArg Prod.fst (heads.booked_register_address joint book choice live x large occupied s v j)
  let pull := (B).numberedRetainedRead (sheet) s.occupation s.compatible (ar) (idx) (u₀) t
  let spin := s.registerSpin (lo) (num) (support)
    (heads.booked_register_degree joint book choice live x large occupied s square) k
  refine (finiteOrdinal_cast (lo).regDegree eq (spin (pull.symm z₁))).trans ?_
  let d₁ := (s.registerIndex_degree (lo) (num) (support) (degree₀) ((idx).symm k)).trans
    (congrArg (lo).regDegree ((idx).apply_symm_apply k))
  refine (canonicalOrdinal d₁ (pull.symm z₁)).trans ?_
  exact carrierOrdinal ((B).retainedRead_symm_heq (sheet) s.occupation s.compatible
    (ar) (idx) (u₀) t z₁)

theorem bookedRegJointSpin_eq (j : Fin ((lo).regArity v)) :
    (rJoint) j = (rs) j := by
  let t := ((rr).index j).val
  kernel_exact (apply_raw% (sameNumbering ((rJoint) j) ((rs) j))
    (fun z₁ : (row₀) t => sameOrdinal
      (heads.pointLetter_ordinal joint x (site₀) (labels₀) t.1 (square x) t.2 z₁)
      (heads.portCell_heq x (site₀) t.1 ((labels₀) t.1) t.2 z₁)
      (heads.bookedRegSpin_ordinal joint book choice live x large occupied s v square j z₁)))

end Holant.Oracle.Modular.TerminalProjectors
