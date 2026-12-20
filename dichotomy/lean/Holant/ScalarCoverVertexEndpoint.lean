import Holant.ExplicitApplication
import Holant.KernelExact
import Holant.ScalarCoverVertexMeasured
import Holant.ScalarCoverVertexRegister
import Holant.ScalarCoverVertexAlign
import Holant.ScalarCoverBookedGauge
import Holant.ScalarCoverVertexContact

/-! At a retained forward endpoint, the measured label fixes precisely
the reindexed local lift, transported into the computed slot basis. -/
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
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)
  (book : ∀ x,NormalBook (model x).model)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x c,heads.P ⟨x,c⟩ (choice x c) ≠ 0)
  (x : X)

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
local notation "keep₀" => (retained s.occupation (u₀))

local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)
local notation "row₀" => ((W).Row (site₀) (s.occupation () (site₀)).val)

local notation "rSpin" => (fun j => Fin ((lo).regDegree ((lo).regAddress v j).1))

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl
local notation "rs" => (heads.bookedRegSpin joint book choice live x large occupied s v square)
local notation "ν₀" => (model x).model.place

local notation "wire₀" => (fun i : Fin ((lo).regArity v) => ((lo).regAddress v i).1)
local notation "name₀" => (fun i => localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x (site₀) i)
local notation "atNumber" => (fun t : (W).Positions (site₀) =>
  slotNumber (model:=model) ((name₀) t.1) (((B).rename ⟨(site₀),t.1⟩).axis t.2))
local notation "labels₀" => (s.occupation () (site₀)).val
local notation "atBlock" => (fun i => heads.localBlockEquiv x (site₀) i ((labels₀) i))

variable (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)

local notation "U₀" => (fun t : (W).Positions (site₀) =>
  heads.portLetter x (site₀) t.1 ((labels₀) t.1) pop u t.2 (large x))
local notation "R₀" => (fun t : (keep₀) => ((U₀) t.val).map (ν₀).reduce)
local notation "move₀" => heads.bookedOperator joint book choice live x large occupied s v square (R₀)

local notation "rJoint" => (heads.bookedRegJointSpin joint book choice live x large occupied s v square)
local notation "matrices₀" => (∀ i : (W).Positions (site₀),Matrix ((row₀) i) ((row₀) i) (Ω x))
local notation "slotRead" => (heads.siteSlotRead joint x (site₀) (labels₀) (square x))
local notation "regMove" => (heads.bookedRegisterMove joint book choice live x large occupied s v square)
local notation "regBack" => (heads.bookedRegisterBack joint book choice live x large occupied s v square)

set_option maxHeartbeats 1100000 in
omit [∀ x,CharP (Ω x) (p x)] in
theorem bookedEndpoint_measured (i : Fin ((lo).regArity v))
    (R : Relay.Label ((rSpin) i) (Ω x))
    (measured : heads.MeasuredAt joint x pop u (choice x) (live x)
      ((lo).registeredPlace ((wire₀) i)) R) :
    let t := ((rr).index i).val
    heads.MeasuredLetter joint x pop u (((name₀) t.1).2,(atNumber) t) ((atBlock) t.1) R := by
  let t := ((rr).index i).val
  have number := heads.bookedPoint_place joint book choice live x large occupied s v i
  have label := heads.site_label choice live x (site₀) (labels₀)
    (heads.bookedSector_row book choice live x s (site₀)) t.1
  have route := congrArg (fun k => heads.MeasuredAt joint x pop u (choice x) (live x) k R) number
  have block := congrArg (fun b =>
    heads.MeasuredLetter joint x pop u (((name₀) t.1).2,(atNumber) t) b R) label
  kernel_exact (block.mpr (route.mp measured))

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1100000 in
theorem bookedLetter_fixed (i : Fin ((lo).regArity v))
    (forward : ((lo).regAddress v i).2 = false)
    (R : Relay.Label ((rSpin) i) (Ω x))
    (measured : heads.MeasuredAt joint x pop u (choice x) (live x)
      ((lo).registeredPlace ((wire₀) i)) R)
    (H L : (matrices₀)) (undo : ∀ t,L t * H t = 1) (slots : (slotRead) H L) :
    let A := (regMove) H i * (move₀) i * (regBack) L i
    R *ᵥ Weyl.flat A = Weyl.flat A := by
  as_shared_lemma =>
    let retained₀ := (rr).index i
    let t := retained₀.val
    have active := (heads.bookedEndpoint_contact book choice live x s (site₀) retained₀).1
    have direction := congrArg Prod.snd ((rr).ends i)
    have side : (Many.ends (G x) ⟨(site₀),t.1⟩).2 = false := direction.trans forward
    have read := heads.bookedEndpoint_measured joint book choice live x large occupied s v pop u i R measured
    obtain ⟨Q,holds,e₁,digits,pull⟩ := read
    kernel_exact (apply_raw%
      (heads.portLetter_aligned joint x (site₀) (labels₀) t.1 pop u (square x) t.2 (large x))
      active side Q holds ((lo).regDegree ((wire₀) i)) ((rs) i) ((rJoint) i)
      (fun z₁ : (row₀) t => Eq.refl (((rJoint) i z₁).val))
      R e₁ digits pull H L (undo t) slots)

end Holant.Oracle.Modular.TerminalProjectors
