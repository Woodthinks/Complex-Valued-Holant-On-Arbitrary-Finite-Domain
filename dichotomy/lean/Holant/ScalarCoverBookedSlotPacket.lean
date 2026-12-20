import Holant.ScalarCoverBookedComparison
import Holant.ScalarCoverSlotPacket
import Holant.ResidueTerminalPortRouteFrames

/-! To identify an actual packet of measured wire lines it suffices to
check their pullback by the selected slot. This comparison handles both
ends of the wire, even when they belong to the same vertex. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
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

local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl
local notation "rs" => (heads.bookedRegSpin joint book choice live x large occupied s v square)

local instance bookedSlotPacketAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

open Channel.Filtration.Physical Oracle.Chart.JointFrame Pauli.Slot.Array
local notation "labels₀" => (s.occupation () (site₀)).val

local notation "rJoint" => (heads.bookedRegJointSpin joint book choice live x large occupied s v square)

open Descent

open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable
local notation "reg₀" => ((packets.fibre x).reg)
local notation "oldTags" => (heads.bookedOldTag joint book choice live x large occupied s v)
local notation "wireQ" => (resolution (reg₀).p ((reg₀).change (θ x).toRingHom) v)
local notation "numTags" => (fun i => Fin (packets.count x ((lo).registeredPlace ((lo).regAddress v i).1)))

local notation "keptPosition" => (fun i : Fin ((lo).regArity v) => ((rr).index i).val)
local notation "side₀" => (fun i : Fin ((lo).regArity v) =>
  dual (Many.ends (G x)) (site₀) ((keptPosition) i).1)
local notation "nativeSlot" => (fun i : Fin ((lo).regArity v) =>
  heads.physicalPortMaskRouteSlot x (site₀) (labels₀)
    ((keptPosition) i).1 ((keptPosition) i).2 (large x))
local notation "searchedSlot" => (fun i : Fin ((lo).regArity v) =>
  heads.physicalPortSearchedRouteSlot joint x (site₀) (labels₀)
    ((keptPosition) i).1 ((keptPosition) i).2 (square x))
local notation "nativeQ" => (fun i : Fin ((lo).regArity v) => s.nativeLine (u₀) ((rr).index i))
local notation "regNum" => (fun i : Fin ((lo).regArity v) => ((lo).regAddress v i).1)
local notation "actualQ" => (fun (i : Fin ((lo).regArity v)) (j : (numTags) i) =>
  (packets.line x ((regNum) i) j).map (θ x).toRingHom)

def bookedSlotPacketRead : Prop :=
  ∀ i,∃ e : (numTags) i ≃ (oldTags) i,∀ j,
    reframe ((rJoint) i) ((actualQ) i) j =
      ((searchedSlot) i).V * (((nativeSlot) i).U * orientLabel ((side₀) i) ((nativeQ) i (e j)) *
        ((nativeSlot) i).V) * ((searchedSlot) i).U

omit [∀ x,Fintype (J x)] [∀ x,CharP (Ω x) (p x)] in
theorem booked_resolution (i : Fin ((lo).regArity v)) (j : (numTags) i) :
    (wireQ) i j = orientLabel ((side₀) i) ((actualQ) i j) := by
  have direction := congrArg Prod.snd ((rr).ends i)
  have side : (side₀) i = ((lo).regAddress v i).2 := direction
  rw [side]
  change (if ((lo).regAddress v i).2 then opposite ((actualQ) i) else (actualQ) i) j = _
  cases ((lo).regAddress v i).2 <;> rfl

omit [∀ x,Fintype (J x)] in
theorem bookedPacketRead_of_slot
    (measured : heads.bookedSlotPacketRead joint book choice live x large occupied s v square packets) :
    heads.bookedPacketRead joint book choice live x large occupied s v square packets := by
  intro H L _ _ gauges i
  refine (measured i).elim fun e read => ?_
  refine ⟨e,fun j => ?_⟩
  let t := (keptPosition) i
  have slot := gauges t.1 t.2
  exact (heads.booked_resolution joint book choice live x large occupied s v packets i j).trans
    (@slotPacket_move _ _ D (Ω x) _ _ (fun a b => Classical.propDecidable (a = b)) _ _
      ((side₀) i) ((rs) i) ((rJoint) i) (H t) (L t)
      ((nativeSlot) i).U ((searchedSlot) i).U ((nativeSlot) i).V ((searchedSlot) i).V
      ((nativeSlot) i).inverse slot.1 slot.2 ((nativeQ) i (e j)) ((actualQ) i j) (read j))

end Holant.Oracle.Modular.TerminalProjectors
