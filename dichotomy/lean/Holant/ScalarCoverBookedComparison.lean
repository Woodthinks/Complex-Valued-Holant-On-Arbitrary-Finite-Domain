import Holant.ScalarCoverBookedGauge
import Holant.ScalarCoverBookedTest
import Holant.ScalarCoverNativePacket
import Holant.MachineFibrePhysicalBounds

/-! The physical coefficients and selected register lines use one
joint frame. Matching its line enumeration to the original physical
packet provides both the edge and vertex certificates of the solver. -/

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
local notation "d" => Fintype.card D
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

local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)
local notation "row₀" => ((W).Row (site₀) (s.occupation () (site₀)).val)

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl
local notation "rs" => (heads.bookedRegSpin joint book choice live x large occupied s v square)

local instance bookedComparisonAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

local notation "coeff" => (heads.bookedCoefficients joint book choice live large occupied packets)
local notation "filled" => (packets.filled (coeff))

open Channel.Filtration.Physical Oracle.Chart.JointFrame Pauli.Slot.Array
local notation "labels₀" => (s.occupation () (site₀)).val

local notation "rowValue" => (heads.bookedRegisterRow joint book choice live x large occupied s v square)
local notation "pairValue" => (heads.bookedPureMatrix joint book choice live x large occupied s v square)

open Descent
local notation "matrices₀" => (∀ i : (W).Positions (site₀),Matrix ((row₀) i) ((row₀) i) (Ω x))
local notation "slotRead" => (heads.siteSlotRead joint x (site₀) (labels₀) (square x))

local notation "regMove" => (heads.bookedRegisterMove joint book choice live x large occupied s v square)
local notation "regBack" => (heads.bookedRegisterBack joint book choice live x large occupied s v square)
local notation "pureMove" => (heads.bookedPureMove joint book choice live x large occupied s v square)
local notation "pureBack" => (heads.bookedPureBack joint book choice live x large occupied s v square)

open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable
local notation "reg₀" => ((packets.fibre x).reg)
local notation "oldTags" => (heads.bookedOldTag joint book choice live x large occupied s v)
local notation "oldLines" => (heads.bookedOldPacket joint book choice live x large occupied s v square)
local notation "wireQ" => (resolution (reg₀).p ((reg₀).change (θ x).toRingHom) v)
local notation "numTags" => (fun i => Fin (packets.count x ((lo).registeredPlace ((lo).regAddress v i).1)))

/-- At each registered incidence, the actual numerical packet equals
the conjugated packet, in a possibly different order. -/
def bookedPacketRead : Prop :=
  ∀ H L : (matrices₀), (∀ i,H i * L i = 1) → (∀ i,L i * H i = 1) → (slotRead) H L →
    ∀ i,∃ e : (numTags) i ≃ (oldTags) i,
      ∀ j,(wireQ) i j = moved ((regMove) H) ((regBack) L) (oldLines) i (e j)

omit [∀ x,Fintype (J x)] in
theorem bookedOldPacket_certificate
    (i : Fin ((lo).regArity v)) (width : (lo).regDegree ((lo).regAddress v i).1 < p x) :
    PacketCertificate ((oldLines) i) := by
  let j := (rr).index i
  have card : Fintype.card ((row₀) j.val) = (lo).regDegree ((lo).regAddress v i).1 :=
    (Fintype.card_congr ((rs) i)).trans (Fintype.card_fin _)
  have unit : (Fintype.card ((row₀) j.val) : Ω x) ≠ 0 := by
    intro gone
    have dvd := (CharP.cast_eq_zero_iff (Ω x) (p x) _).mp gone
    exact (card.trans_lt width).not_ge (Nat.le_of_dvd Fintype.card_pos dvd)
  exact (s.nativeLine_certificate (u₀) j unit).reindex ((rs) i).symm

theorem booked_terminal_pair
    (read : heads.bookedPacketRead joint book choice live x large occupied s v square packets) :
    letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
    ∃ H L : (matrices₀), (∀ i,H i * L i = 1) ∧ (∀ i,L i * H i = 1) ∧ (slotRead) H L ∧
      ∃ tile : Fibre.TerminalComparison ((filled) x) (Ω x) v,
        tile.registered = (rowValue) ∧ tile.slot = (regMove) H ∧ tile.unslot = (regBack) L ∧
          ∀ i,∃ e : (numTags) i ≃ (oldTags) i,
            ∀ j,(wireQ) i j = moved tile.slot tile.unslot (oldLines) i (e j) := by
  refine (heads.booked_filled_coefficients joint book choice live x large occupied s v square packets).elim
    fun c family => ?_
  refine family.elim fun H pair => ?_
  refine pair.elim fun L props => ?_
  have hl := props.1
  have lh := props.2.1
  have slots := props.2.2.1
  have value := props.2.2.2
  have inv := heads.bookedRegisterMove_inverse joint book choice live x large occupied s v square hl
  have rev := heads.bookedRegisterBack_inverse joint book choice live x large occupied s v square lh
  have pureRev := heads.bookedPureBack_inverse joint book choice live x large occupied s v square lh
  have reads := read H L hl lh slots
  let _ : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  let tile : Fibre.TerminalComparison ((filled) x) (Ω x) v := {
      Tag := (oldTags)
      tags := heads.bookedOldTag_nonempty joint book choice live x large occupied s v
      old := (oldLines)
      registered := (rowValue)
      regTest := heads.bookedRegisterRow_tested joint book choice live x large occupied s v square
      slot := (regMove) H
      unslot := (regBack) L
      slot_inv := inv
      unslot_inv := rev
      label := by
        intro i j
        obtain ⟨e,he⟩ := reads i
        exact .inr ⟨e j,he j⟩
      first := (pureMove) H false
      last := (pureMove) H true
      unfirst := (pureBack) L false
      unlast := (pureBack) L true
      undo_first := pureRev false
      undo_last := pureRev true
      pure := (pairValue)
      pure_live := heads.bookedPureMatrix_nonzero joint book choice live x large occupied s v square
      scalar := c
      scalar_live := c.ne_zero
      coefficients := value }
  exact ⟨H,L,hl,lh,slots,tile,rfl,rfl,rfl,reads⟩

theorem booked_terminal_comparison (hp : w < p x)
    (read : heads.bookedPacketRead joint book choice live x large occupied s v square packets) :
    Nonempty (letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra; Fibre.TerminalComparison ((filled) x) (Ω x) v) ∧
      ∀ i,PacketCertificate ((wireQ) i) := by
  let _ : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  refine (heads.booked_terminal_pair joint book choice live x large occupied s v square packets read).elim
    fun _ family => ?_
  refine family.elim fun _ props => ?_
  refine props.2.2.2.elim fun tile table => ?_
  have reads := table.2.2.2
  refine ⟨⟨tile⟩,?_⟩
  intro i
  obtain ⟨e,he⟩ := reads i
  have certificate := heads.bookedOldPacket_certificate joint book choice live x large occupied s v
    square i ((packets.width x ((lo).regAddress v i).1).trans_lt hp)
  exact certificate.change_numbered (tile.slot_inv i) (tile.unslot_inv i) e he

omit [∀ x,CharP (Ω x) (p x)] in
theorem booked_filled_bounded {m : ℕ} (arity : ∀ u,Fintype.card ((S x).I u) ≤ m)
    (room : d ≤ w) : ((filled) x).Bounded w (m * d) := by
  have degree (i : Fin ((S x).formalSize d)) : (lo).degree i ≤ w :=
    Nat.le_trans (Nat.le_of_lt_succ
      ((Data.jointShape joint choice live x (Data.PhysicalLayout.formalPlace (S x) i).1)
        (Data.PhysicalLayout.formalPlace (S x) i).2).isLt) room
  have h := (lo).skeleton_bounded (packets.line x) degree arity
  exact ⟨h.width,h.short,h.small,h.few⟩

theorem booked_filled_valid {m : ℕ} (arity : ∀ u,Fintype.card ((S x).I u) ≤ m)
    (room : d ≤ w) (hp : w < p x)
    (read : ∀ v,heads.bookedPacketRead joint book choice live x large occupied s v square packets) :
    letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra; ((filled) x).Valid w (m * d) (Ω x) := by
  let _ : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  have comparison := fun v =>
    heads.booked_terminal_comparison joint book choice live x large occupied s v square packets hp (read v)
  exact Fibre.valid_of_terminal_comparisons
    (heads.booked_filled_bounded joint book choice live x large occupied packets arity room)
    ((reg₀).edges_of_resolutions (fun v => (comparison v).2))
    (fun v => Classical.choice (comparison v).1)

end Holant.Oracle.Modular.TerminalProjectors
