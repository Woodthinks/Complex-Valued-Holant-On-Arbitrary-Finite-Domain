import Holant.MachineFibreTerminalNames
import Holant.MachineFibreFieldLayout

/-! The joint solver wiring and its key reader over the terminal field.
The extension keeps the original vertex, port, wire and slot books. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Chart Matrix Physical PhysicalLayout Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {X D : Type} [Fintype D] [Nonempty D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Algebra (S x).K (K x)] {e : Oracle.Index K} {a b d : ℕ} [NeZero a] [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (K w.1)}
  {Q : ∀ w : HeadRequest S,Fin b → Fin a → Matrix (D × D) (D × D) (K w.1)}
  (A : JointFrame.Aligned d ((wireIndex S).inspect enc) (e.pull Sigma.fst) P Q)
  (choice : ∀ x,(S x).C → Fin b) (live : ∀ x c,P ⟨x,c⟩ (choice x c) ≠ 0)
  (layout : ∀ x,BondLayout (S x) a)
  (degree : ∀ x i,(layout x).degree i = formalJointDegree A choice live x i)
  (purePositive : ∀ x i,(layout x).IsPure i → 0 < (layout x).degree i)
  (labels : ∀ x,Fin ((layout x).layout.regBook.entries.length) → Type)
  [finite : ∀ x i,Fintype (labels x i)]
  (packet : ∀ x i,labels x i → Relay.Label (Fin ((layout x).layout.regDegree i)) (K x))

local notation "S'" => (Data.extendCoefficients (S := S) e (fun x => algebraMap (Data.K (S x)) (K x)))
local notation "B" => (fun x => PhysicalLayout.skeleton (BondLayout.layout (layout x)) (K x) (labels x) (packet x))
local notation "coord" => (sectorSlotCoordinates A choice live layout degree purePositive)

def jointTerminalWiring (x : X) : Fibre.SectorWiring (d := S' x) (B x)
    (fun wire => sectorCoordinate A.sectors x wire (choice x wire)) := by
  letI : ∀ i : Fin ((BondLayout.extendCoefficients (f := e) layout x).layout.regBook.entries.length),
      Fintype (labels x i) := finite x
  exact (((BondLayout.extendCoefficients (f := e) layout) x).layout).sectorWiring (packet x) (coord x)

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem jointTerminalWiring_oriented (x : X) :
    (jointTerminalWiring A choice live layout degree purePositive labels packet x).Oriented := by
  let _ : ∀ i : Fin ((BondLayout.extendCoefficients (f := e) layout x).layout.regBook.entries.length),
      Fintype (labels x i) := finite x
  exact (((BondLayout.extendCoefficients (f := e) layout) x).layout).sectorWiring_oriented (packet x) (coord x)

omit [NeZero a] in
theorem InputData.access_joint_terminalFibre (data : InputData enc S)
    (extension : Extension.Indexed enc (order S) e)
    (reads : BondLayout.Reads enc layout)
    (selected : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) choice)
    (skeleton : Fibre.Access enc e B) :
    Fibre.Access enc e (terminalFibre A.sectors choice
      (jointTerminalWiring A choice live layout degree purePositive labels packet)
      (jointTerminalWiring_oriented A choice live layout degree purePositive labels packet)) := by
  apply data.access_terminalFibre A.sectors choice
    (jointTerminalWiring A choice live layout degree purePositive labels packet)
    (jointTerminalWiring_oriented A choice live layout degree purePositive labels packet)
    extension selected skeleton
  intro Y code r i z hr hi h₀ h₁ h₂
  let A' : JointFrame.Aligned d ((wireIndex S').inspect enc) (e.pull Sigma.fst) P Q := A
  let _ : ∀ x,∀ i : Fin ((BondLayout.extendCoefficients (f := e) layout x).layout.regBook.entries.length),
      Fintype (labels x i) := finite
  have names := (data.extendCoefficients e extension).read_joint_names A' choice live
    (BondLayout.extendCoefficients (f := e) layout) degree purePositive labels packet r i z
    (BondLayout.Reads.extendCoefficients layout reads extension) selected hr hi h₀ h₁ h₂
  exact names

namespace PhysicalLayout.HeadPacketReads

variable {w : ℕ} (packetRead : HeadPacketReads enc e (fun x => (layout x).layout) w)

local notation "labelsP" => (fun x i => Fin (HeadPacketReads.count packetRead x (PhysicalLayout.registeredPlace (BondLayout.layout (layout x)) i)))
local notation "wireP" => (jointTerminalWiring A choice live layout degree purePositive labelsP (HeadPacketReads.line packetRead))
local notation "orientedP" => (jointTerminalWiring_oriented A choice live layout degree purePositive labelsP (HeadPacketReads.line packetRead))

omit [NeZero a] in
/-- Active solver keys are decoded through the same physical layout,
searched joint frame and registered packets used by the fibre. -/
theorem active_joint_terminal_access (data : InputData enc S)
    (extension : Extension.Indexed enc (order S) e)
    (reads : BondLayout.Reads enc layout)
    (selected : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) choice)
    (ops : e.RingOps false (fun _ => True) enc) :
    Fibre.Access enc e (terminalFibre A.sectors choice wireP orientedP) := by
  have skeleton : Fibre.Access enc e (fun x => (((BondLayout.extendCoefficients (f := e) layout) x).layout).skeleton
      (K x) (labelsP x) (packetRead.line x)) := packetRead.access reads.physical ops
  exact data.access_joint_terminalFibre A choice live layout degree purePositive labelsP packetRead.line
    extension reads selected skeleton

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem active_joint_terminal_value (x : X) :
    (terminalFibre A.sectors choice wireP orientedP x).value =
      (S x).terminalSectorValue (algebraMap (S x).K (K x))
        (fun c => A.sectors.U ⟨x,c⟩) (fun c => A.sectors.V ⟨x,c⟩) (choice x) :=
  terminalFibre_value A.sectors choice wireP orientedP x

end PhysicalLayout.HeadPacketReads
end Holant.Channel.Filtration.Data
