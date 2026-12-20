import Holant.ScalarCoverBookedOrdinal
import Holant.ScalarCoverSlotSite
import Holant.ScalarCoverBookedPoints
import Holant.ScalarCoverBookedGauge

/-! Identify the local stored register action with the fixed stack
array of the corresponding measured wire, including the dual side. -/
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
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N E) (z x).2}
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

local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)
local notation "row₀" => ((W).Row (site₀) (s.occupation () (site₀)).val)

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl

local instance bookedSlotActionAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

open Channel.Filtration.Physical Oracle.Chart.JointFrame Pauli.Slot.Array
local notation "labels₀" => (s.occupation () (site₀)).val

local notation "rJoint" => (heads.bookedRegJointSpin joint book choice live x large occupied s v square)

open Descent
local notation "matrices₀" => (∀ i : (W).Positions (site₀),Matrix ((row₀) i) ((row₀) i) (Ω x))
local notation "slotRead" => (heads.siteSlotRead joint x (site₀) (labels₀) (square x))

local notation "port₀" => (fun i : Fin ((lo).regArity v) => ((rr).index i).val)
local notation "wire₀" => (fun i : Fin ((lo).regArity v) => ((lo).regAddress v i).1)
local notation "name₀" => (fun i => localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x (site₀) i)
local notation "atNumber" => (fun t : (W).Positions (site₀) =>
  slotNumber (model:=model) ((name₀) t.1) (((B).rename ⟨(site₀),t.1⟩).axis t.2))
local notation "atBlock" => (fun i => heads.localBlockEquiv x (site₀) i ((labels₀) i))

local notation "regMove" => (heads.bookedRegisterMove joint book choice live x large occupied s v square)
local notation "regBack" => (heads.bookedRegisterBack joint book choice live x large occupied s v square)

private theorem lookupAtLabel {A Z K : Type} {J : A → Type}
    (lookup : ∀ a,Z → J a → K) (pick : ∀ a,J a) (p : A × Z) (a : A)
    (z : Z) (j : J a) (place : p = (a,z)) (label : j = pick a) :
    lookup p.1 p.2 (pick p.1) = lookup a z j := by
  subst p j
  rfl

private theorem transferStack {K X : Type} [Field K] {m : ℕ}
    (H L : Matrix X X K) {u v : X ≃ Fin m} {b c : Bool}
    {R T : ℕ × ℕ → ℕ × ℕ → K} (spin : u = v) (side : b = c) (num : R = T)
    (hit : let U := H.submatrix u.symm u.symm
           let V := L.submatrix u.symm u.symm
           (if c then stack Vᵀ Uᵀ else stack U V) =
             Matrix.of (fun a b => T (a.1.val,a.2.val) (b.1.val,b.2.val))) :
    let U := H.submatrix u.symm v.symm
    let V := L.submatrix v.symm u.symm
    (if b then stack Vᵀ Uᵀ else stack U V) =
      Matrix.of (fun a b => R (a.1.val,a.2.val) (b.1.val,b.2.val)) := by
  subst v c T
  exact hit

def registeredArray (k : (S x).C × Fin d) : ℕ × ℕ → ℕ × ℕ → Ω x :=
  heads.slotAtNumber joint ⟨x,k.1⟩ k.2 ⟨choice x k.1,live x k.1⟩

theorem bookedSlot_action (H L₁ : (matrices₀)) (read : (slotRead) H L₁)
    (j : Fin ((lo).regArity v)) :
    let Z := heads.registeredArray joint choice live x ((lo).registeredPlace ((wire₀) j))
    let U := (regMove) H j
    let V := (regBack) L₁ j
    (if ((lo).regAddress v j).2 then stack Vᵀ Uᵀ else stack U V) =
      Matrix.of (fun a b => Z (a.1.val,a.2.val) (b.1.val,b.2.val)) := by
  let t := (port₀) j
  have number := heads.bookedPoint_place joint book choice live x large occupied s v j
  have label := heads.site_label choice live x (site₀) (labels₀)
    (heads.bookedSector_row book choice live x s (site₀)) t.1
  have value := lookupAtLabel (A:=(S x).C) (Z:=Fin d) (K:=ℕ × ℕ → ℕ × ℕ → Ω x)
    (J:=fun c => Cut.Used (heads.P ⟨x,c⟩))
    (fun c z b => heads.slotAtNumber joint ⟨x,c⟩ z b)
    (fun c => ⟨choice x c,live x c⟩) ((lo).registeredPlace ((wire₀) j))
    ((name₀) t.1).2 ((atNumber) t) ((atBlock) t.1) number label
  have direction := congrArg Prod.snd ((rr).ends j).symm
  have side : ((lo).regAddress v j).2 = dual (Many.ends (G x)) (site₀) t.1 :=
    direction
  have eq := heads.bookedRegJointSpin_eq joint book choice live x large occupied s v square j
  have hit := (apply_raw% (heads.siteSlot_matrix joint x (site₀) (labels₀) (square x) H L₁ read)
    (large x) t ((lo).regDegree ((wire₀) j)) ((rJoint) j)
    (fun y : (row₀) t => Eq.refl (((rJoint) j) y).val))
  kernel_exact (apply_raw% (transferStack (H t) (L₁ t) eq side value) hit)

end Holant.Oracle.Modular.TerminalProjectors
