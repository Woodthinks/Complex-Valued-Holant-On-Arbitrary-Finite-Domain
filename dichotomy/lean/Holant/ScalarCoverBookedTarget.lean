import Holant.SharedTheorem
import Holant.KernelExact
import Holant.ExplicitApplication
import Holant.ScalarCoverBookedTile
import Holant.ScalarCoverBookedCoefficients
import Holant.ScalarCoverJointKey
import Holant.ScalarCoverSiteCarrier

/-! The actual output alphabets are numbered by the selected joint
frame. The target of every local slot is its true solver digit, with
no condition that the input and output enumerations agree. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Pauli.Change.Ready.Retained
open Matrix Oracle.Chart Oracle.Chart.Weyl Channel.Filtration.Data.PhysicalLayout
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  {f : Config D → ℂ} {h : Ready f} {s : Finset I} (r : h.Retained s)
  {Y Z : Type} (R : Y ≃ ↥s) (P : Z ≃ h.LeftOut s) (first : Z → Bool)

variable {D₀ : Y → Type} {A H : Z → Type}
  (read : ∀ i,D (R i).val ≃ D₀ i)
  (left : ∀ j,D (h.tip (P j).val (first j)) ≃ A j)
  (right : ∀ j,D (h.tip (P j).val (!(first j))) ≃ H j)

private theorem tileWordOfDigits
    (target : Config D ≃ (∀ i,D₀ i) × ((∀ j,A j) × (∀ j,H j)))
    (registered : ∀ word i,(target word).1 i = read i (word (R i).val))
    (fst : ∀ word j,(target word).2.1 j = left j (word (h.tip (P j).val (first j))))
    (snd : ∀ word j,(target word).2.2 j = right j (word (h.tip (P j).val (!(first j)))))
    (key : (∀ i,D₀ i) × ((∀ j,A j) × (∀ j,H j))) :
    Weyl.positions (r.tileOrder R P first) (r.tileSpin R P first read left right)
      (target.symm key) = tileWord key.1 key.2.1 key.2.2 := by
  obtain ⟨word,rfl⟩ := target.surjective key
  rw [Equiv.symm_apply_apply]
  funext i
  rcases i with i | j | j
  · exact (registered word i).symm
  · exact (fst word j).symm
  · exact (snd word j).symm

end Holant.Pauli.Change.Ready.Retained

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

private theorem alignedDigit {D : Type} {a m : ℕ} (data : Data D) (v : data.W)
    (digit : data.I v → Fin a → ℕ) (i : data.I v) (t e : Data.FormalEnd data a)
    (x y : Fin m) (ends : t = e) (atSite : data.formalIncidence t = ⟨v,i⟩)
    (read : data.formalIncidence e = ⟨v,i⟩ → x.val = digit i (data.formalSlot e))
    (cell : digit i (data.formalSlot t) = y.val) : x = y := by
  subst e
  exact Fin.ext ((read atSite).trans cell)

private theorem alignedCellDigit {D I : Type} {a m : ℕ} (data : Data D) (v : data.W)
    (digit : data.I v → Fin a → ℕ) (port : I → data.I v) (tip : I → Data.FormalEnd data a)
    (atSite : ∀ t,data.formalIncidence (tip t) = ⟨v,port t⟩)
    (L : I → Type) (word : ∀ t,L t) (t : I) (e : Data.FormalEnd data a)
    (x : Fin m) (y : L t ≃ Fin m) (ends : tip t = e)
    (read : ∀ i,data.formalIncidence e = ⟨v,i⟩ → x.val = digit i (data.formalSlot e))
    (cell : digit (port t) (data.formalSlot (tip t)) = (y (word t)).val) :
    x = y (word t) :=
  alignedDigit data v digit (port t) (tip t) e x (y (word t))
    ends (atSite t) (read _) cell

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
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
local notation "block₀" => (s.blocks (u₀))

local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)
local notation "pp" => (heads.bookedPurePortOrder joint book choice live x large occupied s v)
local notation "row₀" => ((W).Row (site₀) (s.occupation () (site₀)).val)

local notation "rSpin" => (fun j => Fin ((lo).regDegree ((lo).regAddress v j).1))
local notation "pSpin" => (fun b j => Fin ((lo).pureDegree ((lo).pureAddress v j b).1))
local notation "pureTip" => (fun j b => (block₀).ready.tip ((pp).index j).val
  (Data.PhysicalLayout.turn ((pp).first j) b))

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl
local notation "rs" => (heads.bookedRegSpin joint book choice live x large occupied s v square)
local notation "outside₀" => ((W).compatibleSet ((input) x) (site₀) (s.occupation () (site₀)).val (block₀).ready)

local notation "layouts" => (heads.choiceJointLayout joint choice live large (input) (flat) occupied)
local instance bookedTargetAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

local notation "purePositive" => (fun u =>
  heads.booked_layout_positive joint book choice live u large occupied)
local notation "coeff" => (heads.bookedCoefficients joint book choice live large occupied packets)

open Channel.Filtration.Physical Oracle.Chart.JointFrame Pauli.Slot.Array
local notation "labels₀" => (s.occupation () (site₀)).val
local notation "cell₀" => (fun t : (W).Positions (site₀) =>
  heads.pointLetter joint x (site₀) (labels₀) t.1 (square x) t.2)
local notation "rowEq" => (heads.bookedSector_row book choice live x s (site₀))
local notation "carrier₀" => (heads.siteCarrier joint choice live x (site₀) (labels₀) (rowEq) (square x))
local notation "key₀" => (packets.jointKey joint choice live (layouts) (fun _ _ => rfl) (purePositive) x v)
local notation "order₀" => ((outside₀).tileOrder (rr).index (pp).index (pp).first)

private def numberedCell {Y : Type} [Fintype Y] {m n : ℕ}
    (u : Y ≃ Fin m) (size : Fintype.card Y = n) : Y ≃ Fin n :=
  u.trans (finCongr (((Fintype.card_congr u).trans (Fintype.card_fin m)).symm.trans size))

private def numberedTips {I Z : Type} {L : I → Type} [∀ i,Fintype (L i)]
    {m : I → ℕ} (cell : ∀ i,L i ≃ Fin (m i)) (tip : Z → Bool → I) (n : Bool → Z → ℕ)
    (size : ∀ j b,Fintype.card (L (tip j b)) = n b j) (j : Z) (b : Bool) :
    L (tip j b) ≃ Fin (n b j) :=
  numberedCell (cell (tip j b)) (size j b)

def bookedRegJointSpin (j : Fin ((lo).regArity v)) :
    (row₀) ((rr).index j).val ≃ (rSpin) j :=
  numberedCell ((cell₀) ((rr).index j).val)
    ((Fintype.card_congr ((rs) j)).trans (Fintype.card_fin _))

def bookedPureJointSpin (j : Fin ((lo).pureArity v)) (side : Bool) :
    (row₀) ((pureTip) j side) ≃ (pSpin) side j :=
  apply_raw% (numberedTips (Z:=Fin ((lo).pureArity v)) (L:=(row₀)) (cell₀))
    (pureTip) (fun b i => (lo).pureDegree ((lo).pureAddress v i b).1)
    (heads.bookedPureSpin_width joint book choice live x large occupied s v square) j side

def bookedTarget : Config (row₀) ≃ (packets.fibre x).Key v :=
  (carrier₀).trans (key₀)

local notation "rJoint" => (heads.bookedRegJointSpin joint book choice live x large occupied s v square)
local notation "fJoint" => (fun j => heads.bookedPureJointSpin joint book choice live x large occupied s v square j false)
local notation "lJoint" => (fun j => heads.bookedPureJointSpin joint book choice live x large occupied s v square j true)
local notation "jointSpin" => (apply_raw%
  ((outside₀).tileSpin (Y:=Fin ((lo).regArity v)) (Z:=Fin ((lo).pureArity v)))
  (rr).index (pp).index (pp).first (rSpin) ((pSpin) false) ((pSpin) true) (rJoint) (fJoint) (lJoint))
local notation "target₀" => (heads.bookedTarget joint book choice live x large occupied s v square packets)

local notation "axis₀" => (fun i => edge (Many.ends (G x)) (site₀) i)
local notation "digits₀" => (fun (word : Config (row₀)) (i : ports (G x) (site₀)) (a : Fin (Fintype.card D)) =>
  ((joint.books (choice x ((axis₀) i))).letters ⟨⟨x,(axis₀) i⟩,live x ((axis₀) i)⟩
    ((carrier₀) word i) a).val)

theorem bookedTarget_registered (word : Config (row₀)) (j : Fin ((lo).regArity v)) :
    ((target₀) word).1 j = (rJoint) j (word ((rr).index j).val) := by
  let t := ((rr).index j).val
  kernel_exact (apply_raw% (alignedDigit (a:=Fintype.card D) (m:=(lo).regDegree ((lo).regAddress v j).1) (S x) (site₀))
    ((digits₀) word) t.1 (siteEnd (model:=model) x (site₀) t) ((lo).regTip v j).val
    (((target₀) word).1 j) ((rJoint) j (word t)) ((rr).ends j)
    (siteEnd_incidence (model:=model) x (site₀) t)
    (fun hit => packets.joint_register_digit joint choice live (layouts) (fun _ _ => rfl) (purePositive)
      x v j t.1 hit ((carrier₀) word))
    (heads.siteCarrier_digit joint choice live x (site₀) (labels₀) (rowEq) (square x) word t))

set_option maxHeartbeats 1250000 in
private abbrev bookedFirstDigit (word : Config (row₀)) (j : Fin ((lo).pureArity v)) :=
  apply_raw% (alignedCellDigit (I:=(W).Positions (site₀)) (a:=Fintype.card D)
    (m:=(lo).pureDegree ((lo).pureAddress v j false).1) (S x) (site₀)
    ((digits₀) word) (fun t => t.1) (siteEnd (model:=model) x (site₀))
    (siteEnd_incidence (model:=model) x (site₀)) (row₀) word)
    ((pureTip) j false) ((lo).pairEnd v j false) (((target₀) word).2.1 j)
    ((fJoint) j) ((pp).ends j false)
    (fun i hit => packets.joint_first_digit joint choice live (layouts)
      (fun _ _ => rfl) (purePositive) x v j i hit ((carrier₀) word))
    (heads.siteCarrier_digit joint choice live x (site₀) (labels₀) (rowEq) (square x) word ((pureTip) j false))

shared_theorem bookedTarget_first :=
  heads.bookedFirstDigit joint book choice live x large occupied s v square packets

set_option maxHeartbeats 1250000 in
private abbrev bookedLastDigit (word : Config (row₀)) (j : Fin ((lo).pureArity v)) :=
  apply_raw% (alignedCellDigit (I:=(W).Positions (site₀)) (a:=Fintype.card D)
    (m:=(lo).pureDegree ((lo).pureAddress v j true).1) (S x) (site₀)
    ((digits₀) word) (fun t => t.1) (siteEnd (model:=model) x (site₀))
    (siteEnd_incidence (model:=model) x (site₀)) (row₀) word)
    ((pureTip) j true) ((lo).pairEnd v j true) (((target₀) word).2.2 j)
    ((lJoint) j) ((pp).ends j true)
    (fun i hit => packets.joint_last_digit joint choice live (layouts)
      (fun _ _ => rfl) (purePositive) x v j i hit ((carrier₀) word))
    (heads.siteCarrier_digit joint choice live x (site₀) (labels₀) (rowEq) (square x) word ((pureTip) j true))

shared_theorem bookedTarget_last :=
  heads.bookedLastDigit joint book choice live x large occupied s v square packets

theorem bookedTarget_word (key : (packets.fibre x).Key v) :
    Weyl.positions (order₀) (jointSpin) ((target₀).symm key) = tileWord key.1 key.2.1 key.2.2 := by
  kernel_exact (apply_raw% ((outside₀).tileWordOfDigits
    (Y:=Fin ((lo).regArity v)) (Z:=Fin ((lo).pureArity v)))
    (rr).index (pp).index (pp).first (rSpin) ((pSpin) false) ((pSpin) true)
    (rJoint) (fJoint) (lJoint) (target₀)
    (heads.bookedTarget_registered joint book choice live x large occupied s v square packets)
    (heads.bookedTarget_first joint book choice live x large occupied s v square packets)
    (heads.bookedTarget_last joint book choice live x large occupied s v square packets) key)

set_option backward.isDefEq.respectTransparency true in
theorem bookedTarget_table (word : Config (row₀)) :
    θ x ((coeff) x v ((target₀) word)) =
      portCompress (fun i => dual (Many.ends (G x)) (site₀) i)
        (fun i => heads.physicalPortSearchedU joint x (site₀) (labels₀) i (square x))
        (fun i => heads.physicalPortSearchedV joint x (site₀) (labels₀) i (square x))
        (algebraMap (K x) (Ω x) ∘ (S x).table (site₀)) (group ((W).grids (site₀)) (labels₀) word) := by
  kernel_exact ((congrArg (θ x) (packets.joint_key_value joint choice live (layouts) (fun _ _ => rfl) (purePositive)
    x v ((carrier₀) word))).trans
    (heads.siteCarrier_table joint choice live x (site₀) (labels₀) (rowEq) (square x) word))

end Holant.Oracle.Modular.TerminalProjectors
