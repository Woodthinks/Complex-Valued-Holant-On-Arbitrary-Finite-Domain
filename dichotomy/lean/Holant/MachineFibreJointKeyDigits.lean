import Holant.ScalarCoverJointKey
import Holant.MachineFibreDigitColumn

/-! A numbered port word can be read through the same packet key at a transported site. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Oracle Oracle.Book Oracle.Chart Matrix Physical Quadratic.Mixed.WeylNetwork
open scoped Classical
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Algebra (S x).K (K x)] {e : Oracle.Index K} {a b d w : ℕ}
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

variable (x : X) (v : Fin (vertexCount (d:=S x)))

local notation "G" => (layout x).layout
local notation "site" => ((S x).nodes.order.symm v)
local notation "axis" => (fun i => edge (S x).pin (site) i)
local notation "carrier" => (fun i => sectorCoordinate A.sectors x ((axis) i) (choice x ((axis) i)))
local notation "frame" => ((wiring) x)
local notation "ori" => ((oriented) x)


local notation "jkey" => (packets.jointKey A choice live layout degree purePositive x v)
local notation "fibreValue" => (packets.jointCoefficients A choice live layout degree purePositive x v)
local notation "wire" => (fun u i => edge (S x).pin u i)

theorem joint_key_of_digits (u : (S x).W) (owner : u = (site))
    (z : ∀ i : (S x).I u,sectorCoordinate A.sectors x (wire u i) (choice x (wire u i)))
    (read : FormalEnd (S x) a → ℕ)
    (digits : ∀ e i,(S x).formalIncidence e = ⟨u,i⟩ →
      (((A.books (choice x (wire u i))).letters ⟨⟨x,wire u i⟩,live x (wire u i)⟩ (z i))
        ((S x).formalSlot e)).val = read e) :
    ∃ k : (packets.fibre x).Key v,
      fibreValue k = (S x).terminalSectorTable (algebraMap (S x).K (K x))
        (fun e => A.sectors.U ⟨x,e⟩) (fun e => A.sectors.V ⟨x,e⟩) (choice x) u z ∧
      packets.KeyDigits x v k read := by
  subst u
  refine ⟨jkey z,packets.joint_key_value A choice live layout degree purePositive x v z,?_,?_,?_⟩
  · intro j
    have hit := (packets.joint_register_port A choice live layout degree purePositive x v j).symm
    exact (packets.joint_register_digit A choice live layout degree purePositive x v j _ hit z).trans
      (digits _ _ hit)
  · intro j
    have hit := (packets.joint_pure_port A choice live layout degree purePositive x v j false).symm
    exact (packets.joint_first_digit A choice live layout degree purePositive x v j _ hit z).trans
      (digits _ _ hit)
  · intro j
    have hit := (packets.joint_pure_port A choice live layout degree purePositive x v j true).symm
    exact (packets.joint_last_digit A choice live layout degree purePositive x v j _ hit z).trans
      (digits _ _ hit)

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
