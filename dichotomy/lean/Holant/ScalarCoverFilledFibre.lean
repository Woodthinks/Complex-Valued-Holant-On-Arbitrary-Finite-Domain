import Holant.MachineFibreTerminalExtended
import Holant.MachineFibrePhysicalAnswer

/-! Populate the physical packet skeleton with coefficients from the
joint sector reader. The resulting physical fibre has exactly the
terminal sector value for every live selection. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Oracle Oracle.Book Oracle.Chart Matrix Physical Quadratic.Mixed.WeylNetwork
open scoped Classical
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

variable {X D : Type} [Fintype D] [Nonempty D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Algebra (S x).K (K x)] {e : Oracle.Index K} {a b d w : ℕ} [NeZero a] [NeZero b]
  {P : ∀ q : HeadRequest S,Fin b → Matrix D D (K q.1)}
  {Q : ∀ q : HeadRequest S,Fin b → Fin a → Matrix (D × D) (D × D) (K q.1)}
  (A : JointFrame.Aligned d ((wireIndex S).inspect enc) (e.pull Sigma.fst) P Q)
  (choice : ∀ x,(S x).C → Fin b) (live : ∀ x c,P ⟨x,c⟩ (choice x c) ≠ 0)
  (layout : ∀ x,BondLayout (S x) a)
  (degree : ∀ x i,(layout x).degree i = formalJointDegree A choice live x i)
  (purePositive : ∀ x i,(layout x).IsPure i → 0 < (layout x).degree i)
  (packets : HeadPacketReads enc e (fun x => (layout x).layout) w)

local notation "labels" => (fun x i => Fin (packets.count x ((layout x).layout.registeredPlace i)))
local notation "wiring" => (jointTerminalWiring A choice live layout degree purePositive (labels) packets.line)
local notation "oriented" =>
  (jointTerminalWiring_oriented A choice live layout degree purePositive (labels) packets.line)
local notation "B" => (terminalFibre A.sectors choice (wiring) (oriented))

def jointCoefficients : packets.Coefficients :=
  fun x i z => ((B) x).data i z.1 z.2.1 z.2.2

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem joint_filled (x : X) :
    packets.filled (packets.jointCoefficients A choice live layout degree purePositive) x = (B) x :=
  rfl

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem joint_filled_value (x : X) :
    (packets.filled (packets.jointCoefficients A choice live layout degree purePositive) x).value =
      (S x).terminalSectorValue (algebraMap (S x).K (K x))
        (fun c => A.sectors.U ⟨x,c⟩) (fun c => A.sectors.V ⟨x,c⟩) (choice x) :=
  packets.active_joint_terminal_value A choice live layout degree purePositive x

omit [NeZero a] in
theorem joint_coefficients_read (data : InputData enc S)
    (extension : Extension.Indexed enc (order S) e)
    (reads : BondLayout.Reads enc layout)
    (selected : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) choice)
    (ops : e.RingOps false (fun _ => True) enc) :
    packets.ReadCoefficients (packets.jointCoefficients A choice live layout degree purePositive) := by
  have access := packets.active_joint_terminal_access A choice live layout degree purePositive
    data extension reads selected ops
  intro Y code r i z hr hi h₀ h₁ h₂
  exact access.data r i z hr hi h₀ h₁ h₂

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
