import Holant.ScalarCoverVertexContact
import Holant.ScalarCoverBookedPoints
import Holant.ScalarCoverPointLocal
import Holant.ScalarCoverNativePoint
import Holant.ScalarCoverBookedSlotPacket

/-! Combining the two exact slot readings turns the measured numerical
packets into terminal comparisons and certifies the original register
source without any additional packet compatibility assumption. -/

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
local notation "d" => Fintype.card D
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

local notation "rr" => (heads.bookedRegisterPortOrder joint book choice live x large occupied s v)

variable [∀ x,CharP (Ω x) (p x)] (square : ∀ x,(Fintype.card D) ^ 2 < p x)

open Pauli.Change Oracle.Chart.Weyl

local instance bookedAgreementAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable {w : ℕ}
  (packets : Data.PhysicalLayout.HeadPacketReads enc l (fun u => ((heads.choiceJointLayout joint choice live large (heads.bookInput book) (heads.bookInput_flat book) occupied) u).layout) w)

local notation "coeff" => (heads.bookedCoefficients joint book choice live large occupied packets)
local notation "filled" => (packets.filled (coeff))

open Channel.Filtration.Physical Oracle.Chart.JointFrame Pauli.Slot.Array
local notation "labels₀" => (s.occupation () (site₀)).val

local notation "rJoint" => (heads.bookedRegJointSpin joint book choice live x large occupied s v square)

open Descent

open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable
local notation "reg₀" => ((packets.fibre x).reg)
local notation "wireQ" => (resolution (reg₀).p ((reg₀).change (θ x).toRingHom) v)

local notation "wire₀" => (fun i : Fin ((lo).regArity v) => ((lo).regAddress v i).1)
local notation "packet₀" => (fun i => packets.line x ((wire₀) i))

local notation "pointReads" => (heads.bookedPointReads joint book choice live x large occupied packets)

omit [∀ x,Fintype (J x)] in
private theorem bookedPacketAtPort (u : Fin (G x).vertices)
    (retained₀ : retained s.occupation ((),u)) (wide : d < p x) (size : d ^ 2 < p x)
    {n r : ℕ} (line : Fin r → Relay.Label (Fin n) (J x))
    (spin : (model x).model.scan.Selection.Row u (s.occupation () u).val retained₀.val ≃ Fin n)
    (ordinal : ∀ y,(spin y).val =
      (heads.pointLetter joint x u (s.occupation () u).val retained₀.val.1 size retained₀.val.2 y).val)
    (reading :
      let t := retained₀.val
      let head := localHead (T:=T) (ρ:=ρ) (e:=e) (i₀:=i₀) (z:=z) (G:=G) x u t.1
      let number := heads.numberedSlots head (((model x).model.placement.viewed.rename ⟨u,t.1⟩).axis t.2)
      heads.pointRead joint head number (heads.localBlockEquiv x u t.1 ((s.occupation () u).val t.1)) line) :
    let t := retained₀.val
    let searched := heads.physicalPortSearchedRouteSlot joint x u (s.occupation () u).val t.1 t.2 size
    let native := heads.physicalPortMaskRouteSlot x u (s.occupation () u).val t.1 t.2 wide
    ∃ e : Fin r ≃ s.nativeTag ((),u) retained₀,∀ j,
      reframe spin (fun k => (line k).map (θ x).toRingHom) j =
        searched.V * (native.U * orientLabel (dual (Many.ends (G x)) u t.1)
          (s.nativeLine ((),u) retained₀ (e j)) * native.V) * searched.U := by
  let t := retained₀.val
  have contact := heads.bookedEndpoint_contact book choice live x s u retained₀
  refine contact.2.elim fun marked numbered => ?_
  refine numbered.elim fun order along => ?_
  kernel_exact (apply_raw% (heads.pointRead_local joint x u (s.occupation () u).val t.1 size t.2)
    wide n r line spin ordinal reading (s.nativeTag ((),u) retained₀)
    (fun a : s.nativeTag ((),u) retained₀ =>
      orientLabel (dual (Many.ends (G x)) u t.1) (s.nativeLine ((),u) retained₀ a))
    contact.1 marked order along)

omit [∀ x,Fintype (J x)] in
theorem bookedPoint_slots (reads : (pointReads)) :
    heads.bookedSlotPacketRead joint book choice live x large occupied s v square packets := by
  intro i
  let retained₀ := (rr).index i
  kernel_exact (apply_raw% (heads.bookedPacketAtPort joint book choice live x s)
    (site₀) retained₀ (large x) (square x)
    ((lo).regDegree ((wire₀) i)) (packets.count x ((lo).registeredPlace ((wire₀) i)))
    ((packet₀) i) ((rJoint) i)
    (fun y : (model x).model.scan.Selection.Row (site₀) (labels₀) retained₀.val =>
      Eq.refl (((rJoint) i) y).val)
    (heads.bookedPoint_read joint book choice live x large occupied s v packets reads i))

omit [∀ x,Fintype (J x)] in
theorem bookedPoint_packets (reads : (pointReads)) :
    heads.bookedPacketRead joint book choice live x large occupied s v square packets :=
  heads.bookedPacketRead_of_slot joint book choice live x large occupied s v square packets
    (heads.bookedPoint_slots joint book choice live x large occupied s v square packets reads)

include s square

theorem booked_terminal_tiles (hp : w < p x) (reads : (pointReads)) :
    Nonempty (letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra; Fibre.TerminalComparison ((filled) x) (Ω x) v) ∧
      ∀ i,PacketCertificate ((wireQ) i) :=
  heads.booked_terminal_comparison joint book choice live x large occupied s v square packets hp
    (heads.bookedPoint_packets joint book choice live x large occupied s v square packets reads)

theorem booked_point_valid {m : ℕ} (arity : ∀ u,Fintype.card ((S x).I u) ≤ m)
    (room : d ≤ w) (hp : w < p x) (reads : (pointReads)) :
    letI : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra; ((filled) x).Valid w (m * d) (Ω x) :=
  heads.booked_filled_valid joint book choice live x large occupied s square packets arity room hp
    (fun v => heads.bookedPoint_packets joint book choice live x large occupied s v square packets reads)

end Holant.Oracle.Modular.TerminalProjectors
