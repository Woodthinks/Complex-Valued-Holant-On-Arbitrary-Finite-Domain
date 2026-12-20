import Holant.SharedTheorem
import Holant.KernelExact
import Holant.ExplicitApplication
import Holant.ScalarCoverBookedTarget
import Holant.ScalarCoverSiteGauge
import Holant.ScalarCoverTileGauge

/-! Transport the real occupied table to the key of the physical packet
fibre. The same slot matrices act on the observables and on the table.
Both source and target spin enumerations are explicit. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Pauli.Change.Ready.Retained
open Matrix Oracle.Chart Oracle.Chart.Weyl
open scoped Classical

private theorem tileChangeFromSpins
    {I Y Z K : Type} [Fintype I] [eqI : DecidableEq I] [Fintype Y] [Fintype Z] [Field K]
    {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
    {D₀ : Y → Type} {A H : Z → Type} [∀ i,Fintype (D₀ i)] [∀ j,Fintype (A j)] [∀ j,Fintype (H j)]
    {f : Config D → ℂ} {h : Ready f} {s : Finset I} (r : h.Retained s)
    (R : Y ≃ ↥s) (P : Z ≃ h.LeftOut s) (first : Z → Bool)
    (read : ∀ i,D (R i).val ≃ D₀ i)
    (left : ∀ j,D (h.tip (P j).val (first j)) ≃ A j)
    (right : ∀ j,D (h.tip (P j).val (!(first j))) ≃ H j)
    (out : ∀ i,D (R i).val ≃ D₀ i)
    (fst : ∀ j,D (h.tip (P j).val (first j)) ≃ A j)
    (snd : ∀ j,D (h.tip (P j).val (!(first j))) ≃ H j)
    (L : ∀ i,Matrix (D i) (D i) K)
    (g : Config D → K) (a : (∀ i,D₀ i) → (∀ j,A j) → (∀ j,H j) → K) (c : K)
    (native : ∀ b x y,g (r.tileSource R P first read left right b x y) = c * a b x y)
    (q : Config D) (b : ∀ i,D₀ i) (x : ∀ j,A j) (y : ∀ j,H j)
    (target : Oracle.Chart.Weyl.positions (r.tileOrder R P first) (r.tileSpin R P first out fst snd) q = tileWord b x y) :
    (Oracle.Chart.Weyl.kron L *ᵥ g) q = c * tileChange
      (fun i => (L (R i).val).submatrix (out i).symm (read i).symm)
      (fun j => (L (h.tip (P j).val (first j))).submatrix (fst j).symm (left j).symm)
      (fun j => (L (h.tip (P j).val (!(first j)))).submatrix (snd j).symm (right j).symm) a b x y := by
  have same : eqI = Classical.decEq I := Subsingleton.elim _ _
  subst eqI
  let U := fun i => (L (R i).val).submatrix (out i).symm (read i).symm
  let S := fun j => (L (h.tip (P j).val (first j))).submatrix (fst j).symm (left j).symm
  let T := fun j => (L (h.tip (P j).val (!(first j)))).submatrix (snd j).symm (right j).symm
  refine Eq.trans ?_ (tileChange_scale U S T a c b x y)
  exact tileChange_of_positions (r.tileOrder R P first)
    (r.tileSpin R P first read left right) (r.tileSpin R P first out fst snd) L U S T
    (by rintro (i | j | j) <;> rfl) g (fun i z w => c * a i z w) native q b x y target

end Holant.Pauli.Change.Ready.Retained

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

private def moveAtTip {I Z K : Type} {D : I → Type}
    (L : ∀ i,Matrix (D i) (D i) K) (tip : Z → Bool → I) (E : Bool → Z → Type)
    (out inp : ∀ j side,D (tip j side) ≃ E side j) (side : Bool) (j : Z) :
    Matrix (E side j) (E side j) K :=
  (L (tip j side)).submatrix (out j side).symm (inp j side).symm

private theorem moveAtTip_inverse {I Z K : Type} [Field K] {D : I → Type}
    [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] {E : Bool → Z → Type}
    [∀ b j,Fintype (E b j)] [∀ b j,DecidableEq (E b j)]
    (H L : ∀ i,Matrix (D i) (D i) K) (lh : ∀ i,L i * H i = 1)
    (tip : Z → Bool → I) (out inp : ∀ j side,D (tip j side) ≃ E side j)
    (side : Bool) (j : Z) :
    moveAtTip L tip E inp out side j * moveAtTip H tip E out inp side j = 1 :=
  Oracle.Chart.Weyl.rebase_inverse (lh (tip j side)) (out j side) (inp j side)

private theorem scaledAtKey {X Y K : Type} [Field K]
    (e : X ≃ Y) (entry : Y → K) {actual native : X → K} (q c : K)
    (read : ∀ word,entry (e word) = actual word)
    (gauge : ∀ word,actual word = q * native word) (key : Y) {value : K}
    (move : native (e.symm key) = c * value) : entry key = q * c * value := by
  have hit := read (e.symm key)
  rw [Equiv.apply_symm_apply] at hit
  exact (hit.trans (gauge (e.symm key))).trans
    ((congrArg (q * ·) move).trans (mul_assoc _ _ _).symm)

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
local notation "twoway" => (heads.bookedPureSpin joint book choice live x large occupied s v square)
local notation "fs" => (apply_raw% (Ready.Retained.firstSpin (D:=(row₀)) (h:=(block₀).ready)
  (s:=retained s.occupation (u₀)) (Z:=Fin ((lo).pureArity v))) (pp).index (pp).first (pSpin) (twoway))
local notation "ls" => (apply_raw% (Ready.Retained.lastSpin (D:=(row₀)) (h:=(block₀).ready)
  (s:=retained s.occupation (u₀)) (Z:=Fin ((lo).pureArity v))) (pp).index (pp).first (pSpin) (twoway))
local notation "outside₀" => ((W).compatibleSet ((input) x) (site₀) (s.occupation () (site₀)).val (block₀).ready)
local notation "ν₀" => (model x).model.place

local instance bookedGaugeAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

local notation "coeff" => (heads.bookedCoefficients joint book choice live large occupied packets)
local notation "filled" => (packets.filled (coeff))

open Channel.Filtration.Physical Oracle.Chart.JointFrame Pauli.Slot.Array
local notation "labels₀" => (s.occupation () (site₀)).val

local notation "rowValue" => (heads.bookedRegisterRow joint book choice live x large occupied s v square)
local notation "pairValue" => (heads.bookedPureMatrix joint book choice live x large occupied s v square)
local notation "source₀" => (heads.bookedTileSource joint book choice live x large occupied s v square)

local notation "rJoint" => (heads.bookedRegJointSpin joint book choice live x large occupied s v square)
local notation "fJoint" => (fun j => heads.bookedPureJointSpin joint book choice live x large occupied s v square j false)
local notation "lJoint" => (fun j => heads.bookedPureJointSpin joint book choice live x large occupied s v square j true)
local notation "target₀" => (heads.bookedTarget joint book choice live x large occupied s v square packets)

open Descent
local notation "matrices₀" => (∀ i : (W).Positions (site₀),Matrix ((row₀) i) ((row₀) i) (Ω x))
local notation "slotRead" => (heads.siteSlotRead joint x (site₀) (labels₀) (square x))
local notation "native₀" => (fun y : Config (row₀) => Descent.reduce (ν₀) (model x).model.actualPrimal
  (site₀) ((B).word (site₀) (labels₀) y))

def bookedRegisterMove (H : (matrices₀)) (j : Fin ((lo).regArity v)) :
    Matrix ((rSpin) j) ((rSpin) j) (Ω x) :=
  (H ((rr).index j).val).submatrix ((rJoint) j).symm ((rs) j).symm

def bookedRegisterBack (L : (matrices₀)) (j : Fin ((lo).regArity v)) :
    Matrix ((rSpin) j) ((rSpin) j) (Ω x) :=
  (L ((rr).index j).val).submatrix ((rs) j).symm ((rJoint) j).symm

def bookedPureMove (H : (matrices₀)) (side : Bool) (j : Fin ((lo).pureArity v)) :
    Matrix ((pSpin) side j) ((pSpin) side j) (Ω x) :=
  apply_raw% (moveAtTip (Z:=Fin ((lo).pureArity v)) H) (pureTip) (pSpin)
    (heads.bookedPureJointSpin joint book choice live x large occupied s v square) (twoway) side j

def bookedPureBack (L : (matrices₀)) (side : Bool) (j : Fin ((lo).pureArity v)) :
    Matrix ((pSpin) side j) ((pSpin) side j) (Ω x) :=
  apply_raw% (moveAtTip (Z:=Fin ((lo).pureArity v)) L) (pureTip) (pSpin)
    (twoway) (heads.bookedPureJointSpin joint book choice live x large occupied s v square) side j

local notation "regMove" => (heads.bookedRegisterMove joint book choice live x large occupied s v square)
local notation "regBack" => (heads.bookedRegisterBack joint book choice live x large occupied s v square)
local notation "pureMove" => (heads.bookedPureMove joint book choice live x large occupied s v square)
local notation "pureBack" => (heads.bookedPureBack joint book choice live x large occupied s v square)
local notation "tileValue" => (fun (a : ∀ j,(rSpin) j) (u : ∀ j,(pSpin) false j)
  (t : ∀ j,(pSpin) true j) => (rowValue) a * ∏ j,(pairValue) j (t j) (u j))

omit [∀ x,Fintype (J x)] in
theorem bookedRegisterMove_inverse {H L : (matrices₀)} (hl : ∀ i,H i * L i = 1)
    (j : Fin ((lo).regArity v)) : (regMove) H j * (regBack) L j = 1 :=
  rebase_inverse (hl ((rr).index j).val) ((rs) j) ((rJoint) j)

omit [∀ x,Fintype (J x)] in
theorem bookedRegisterBack_inverse {H L : (matrices₀)} (lh : ∀ i,L i * H i = 1)
    (j : Fin ((lo).regArity v)) : (regBack) L j * (regMove) H j = 1 :=
  rebase_inverse (lh ((rr).index j).val) ((rJoint) j) ((rs) j)

omit [∀ x,Fintype (J x)] in
theorem bookedPureBack_inverse {H L : (matrices₀)} (lh : ∀ i,L i * H i = 1)
    (side : Bool) (j : Fin ((lo).pureArity v)) : (pureBack) L side j * (pureMove) H side j = 1 :=
  apply_raw% (moveAtTip_inverse (E:=(pSpin)) H L lh) (pureTip)
    (heads.bookedPureJointSpin joint book choice live x large occupied s v square) (twoway) side j

omit [∀ x,Fintype (J x)] in
theorem booked_reduced_row :
    ∃ c : (Ω x)ˣ, ∀ a u t,(native₀) ((source₀) a u t) = (c : Ω x) * (tileValue) a u t := by
  refine (heads.booked_mask_row joint book choice live x large occupied s v square).elim fun c hc => ?_
  refine ⟨c,fun a u t => ?_⟩
  kernel_exact ((compressActive_mask (Many.ends (G x))
    (fun e => (model x).model.placement.plan.mask e (heads.choiceTags choice live x e))
    (Descent.reduce (ν₀) (model x).model.actualPrimal) (site₀)
    (s.maskDigits (site₀) ((source₀) a u t))).symm.trans (hc a u t))

private abbrev bookedReducedMoveProof (H : (matrices₀)) (c : (Ω x)ˣ)
    (source : ∀ a u t,(native₀) ((source₀) a u t) = (c : Ω x) * (tileValue) a u t)
    (key : (packets.fibre x).Key v) :
    (kron H *ᵥ (native₀)) ((target₀).symm key) =
      (c : Ω x) * tileChange ((regMove) H) ((pureMove) H false) ((pureMove) H true) (tileValue)
        key.1 key.2.1 key.2.2 := by
  kernel_exact (apply_raw% (Ready.Retained.tileChangeFromSpins
    (K:=Ω x) (D:=(row₀)) (D₀:=(rSpin)) (A:=(pSpin) false) (H:=(pSpin) true) (outside₀))
    (rr).index (pp).index (pp).first (rs) (fs) (ls) (rJoint) (fJoint) (lJoint)
    H (native₀) (tileValue) (c : Ω x) source
    ((target₀).symm key) key.1 key.2.1 key.2.2
    (heads.bookedTarget_word joint book choice live x large occupied s v square packets key))

shared_theorem booked_reduced_move :=
  heads.bookedReducedMoveProof joint book choice live x large occupied s v square packets

/-- A single unit and a single family of slot gauges simultaneously
transport every coefficient, with the matrix orientation fixed by the
real pure-port book. -/
private abbrev bookedFilledCoefficientsProof :
    ∃ (c : (Ω x)ˣ) (H L : (matrices₀)),
      (∀ i,H i * L i = 1) ∧ (∀ i,L i * H i = 1) ∧ (slotRead) H L ∧
      ∀ a u t,θ x (((filled) x).data v a u t) =
        (c : Ω x) * tileChange ((regMove) H) ((pureMove) H false) ((pureMove) H true) (tileValue)
          a u t := by
  refine (heads.booked_reduced_row joint book choice live x large occupied s v square).elim
    fun c source => ?_
  refine (heads.siteGauge_exists joint x (site₀) (labels₀) (square x)).elim fun q family => ?_
  refine family.elim fun H pair => ?_
  refine pair.elim fun L props => ?_
  refine ⟨q * c,H,L,props.1,props.2.1,props.2.2.1,fun a u t => ?_⟩
  let key : (packets.fibre x).Key v := (a,u,t)
  kernel_exact (scaledAtKey (target₀) (fun k => θ x ((coeff) x v k))
    (native:=kron H *ᵥ (native₀)) (q : Ω x) (c : Ω x)
    (heads.bookedTarget_table joint book choice live x large occupied s v square packets)
    props.2.2.2 key
    (heads.booked_reduced_move joint book choice live x large occupied s v square packets H c source key))

shared_theorem booked_filled_coefficients :=
  heads.bookedFilledCoefficientsProof joint book choice live x large occupied s v square packets

end Holant.Oracle.Modular.TerminalProjectors
