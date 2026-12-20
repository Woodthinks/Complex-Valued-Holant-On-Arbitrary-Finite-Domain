import Holant.ScalarCoverChosenTile
import Holant.ScalarCoverVertexEndpoint

/-! The edge operators use one reciprocal lift per registered line.
The actual orientation in the fibre determines its action at each site. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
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

local notation "rSpin" => (fun j => Fin ((lo).regDegree ((lo).regAddress v j).1))

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl
local notation "ν₀" => (model x).model.place

local instance bookedDispatchAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

local notation "coeff" => (heads.bookedCoefficients joint book choice live large occupied packets)
local notation "filled" => (packets.filled (coeff))

open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable
local notation "fibre₀" => ((filled) x)
variable (reads : heads.bookedPointReads joint book choice live x large occupied packets)
  (pop : ∀ c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
  (u : heads.PointLines x)
local notation "tile₀" =>
  (heads.bookedTile joint book choice live x large occupied s v square packets reads)
local notation "P₀" => heads.registerLetter joint book choice live x large occupied pop u
local notation "labels₀" => (s.occupation () (site₀)).val
local notation "U₀" => (fun t : (W).Positions (site₀) =>
  heads.portLetter x (site₀) t.1 ((labels₀) t.1) pop u t.2 (large x))
local notation "R₀" => (fun t : (keep₀) => ((U₀) t.val).map (ν₀).reduce)
local notation "move₀" => heads.bookedOperator joint book choice live x large occupied s v square (R₀)
local notation "use₀" => (into (D := (fibre₀).reg.D) (G := (fibre₀).reg.D)
  (fibre₀).reg.p ((P₀) true) ((P₀) false) v)

include s square in
theorem bookedOperator_at :
    (use₀) = (move₀) := by
  funext j
  exact (heads.registerLetter_data joint book choice live x large occupied s v square pop u j).2

omit [∀ x,Fintype (J x)] in
include s square in
theorem bookedPair_at (i : Fin ((lo).regBook.entries.length)) :
    (P₀) false i * (P₀) true i = 1 := by
  obtain ⟨⟨w,j⟩,h⟩ := (lo).registerWiring.surjective ⟨i,false⟩
  have atPort := (heads.registerLetter_data joint book choice live x large occupied s w square pop u j).1
  exact (congrArg (fun e => (P₀) false e * (P₀) true e = 1) (congrArg Sigma.fst h)).mp atPort

theorem bookedPacket_fixed (i : Fin ((lo).regArity v))
    (forward : ((lo).regAddress v i).2 = false)
    (R : Relay.Label ((rSpin) i) (Ω x))
    (measured : heads.MeasuredAt joint x pop u (choice x) (live x)
      ((lo).registeredPlace ((lo).regAddress v i).1) R) :
    letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
    let H : Matrix ((rSpin) i) ((rSpin) i) (Ω x) := (tile₀).slot i
    let U : Matrix ((rSpin) i) ((rSpin) i) (Ω x) := (use₀) i
    let L : Matrix ((rSpin) i) ((rSpin) i) (Ω x) := (tile₀).unslot i
    let A := H * U * L
    R *ᵥ Weyl.flat A = Weyl.flat A := by
  let _ : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  obtain ⟨H,L,_,undo,slots,_,row,back,_⟩ :=
    heads.bookedTile_spec joint book choice live x large occupied s v square packets reads
  dsimp only
  rw [row,back,heads.bookedOperator_at joint book choice live x large occupied s v square packets pop u]
  exact heads.bookedLetter_fixed joint book choice live x large occupied s v square pop u i
    forward R measured H L undo slots

end Holant.Oracle.Modular.TerminalProjectors
