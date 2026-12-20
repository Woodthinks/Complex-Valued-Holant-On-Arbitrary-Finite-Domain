import Holant.ScalarCoverPointAgreement

/-! Choose the tile together with its particular slot gauge. The
registered ket and packet labels are retained for the panel tests. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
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

local notation "row₀" => ((W).Row (site₀) (s.occupation () (site₀)).val)

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl

local instance bookedChosenTileAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

local notation "coeff" => (heads.bookedCoefficients joint book choice live large occupied packets)
local notation "filled" => (packets.filled (coeff))

open Channel.Filtration.Physical Oracle.Chart.JointFrame Pauli.Slot.Array
local notation "labels₀" => (s.occupation () (site₀)).val

local notation "rowValue" => (heads.bookedRegisterRow joint book choice live x large occupied s v square)

open Descent
local notation "matrices₀" => (∀ i : (W).Positions (site₀),Matrix ((row₀) i) ((row₀) i) (Ω x))
local notation "slotRead" => (heads.siteSlotRead joint x (site₀) (labels₀) (square x))

local notation "regMove" => (heads.bookedRegisterMove joint book choice live x large occupied s v square)
local notation "regBack" => (heads.bookedRegisterBack joint book choice live x large occupied s v square)

open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable
local notation "reg₀" => ((packets.fibre x).reg)
local notation "oldTags" => (heads.bookedOldTag joint book choice live x large occupied s v)
local notation "oldLines" => (heads.bookedOldPacket joint book choice live x large occupied s v square)
local notation "wireQ" => (resolution (reg₀).p ((reg₀).change (θ x).toRingHom) v)
local notation "numTags" => (fun i => Fin (packets.count x ((lo).registeredPlace ((lo).regAddress v i).1)))

local notation "pointReads" => (heads.bookedPointReads joint book choice live x large occupied packets)
local notation "fromPoints" => (heads.bookedPoint_packets joint book choice live x large occupied s v square packets)
local notation "comparison₀" => (heads.booked_terminal_pair joint book choice live x large occupied s v square packets)

def bookedTile (reads : (pointReads)) : letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra; Fibre.TerminalComparison ((filled) x) (Ω x) v :=
  ((comparison₀) ((fromPoints) reads)).choose_spec.choose_spec.2.2.2.choose

theorem bookedTile_spec (reads : (pointReads)) :
    letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
    let tile := heads.bookedTile joint book choice live x large occupied s v square packets reads
    ∃ H L : (matrices₀), (∀ i,H i * L i = 1) ∧ (∀ i,L i * H i = 1) ∧ (slotRead) H L ∧
      tile.registered = (rowValue) ∧ tile.slot = (regMove) H ∧ tile.unslot = (regBack) L ∧
        ∀ i,∃ e : (numTags) i ≃ (oldTags) i,
          ∀ j,(wireQ) i j = moved tile.slot tile.unslot (oldLines) i (e j) := by
  let h := (comparison₀) ((fromPoints) reads)
  let inverse := h.choose_spec.choose_spec
  exact ⟨h.choose,h.choose_spec.choose,inverse.1,inverse.2.1,inverse.2.2.1,
    inverse.2.2.2.choose_spec⟩

end Holant.Oracle.Modular.TerminalProjectors
