import Holant.ScalarCoverFilledFibre

/-! Relate the physical packet solver key to the joint carrier at every
incidence, reading each coordinate at its actual, unpadded slot. -/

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

abbrev jointKey : (∀ i,(carrier) i) ≃ (packets.fibre x).Key v :=
  (frame).coordinates (ori) v

local notation "key" => (packets.jointKey A choice live layout degree purePositive x v)
local notation "digits" => (fun (z : ∀ i,(carrier) i) i =>
  (A.books (choice x ((axis) i))).letters ⟨⟨x,(axis) i⟩,live x ((axis) i)⟩ (z i))

theorem joint_key_value (z : ∀ i,(carrier) i) :
    packets.jointCoefficients A choice live layout degree purePositive x v ((key) z) =
      (S x).terminalSectorTable (algebraMap (S x).K (K x))
        (fun e => A.sectors.U ⟨x,e⟩) (fun e => A.sectors.V ⟨x,e⟩) (choice x) (site) z :=
  congrArg ((S x).terminalSectorTable (algebraMap (S x).K (K x))
    (fun e => A.sectors.U ⟨x,e⟩) (fun e => A.sectors.V ⟨x,e⟩) (choice x) (site))
    ((key).symm_apply_apply z)

theorem joint_register_port (j : Fin ((G).regArity v)) :
    (⟨(site),(frame).regPort v j⟩ : Σ u,(S x).I u) = (S x).formalIncidence ((G).regTip v j).val := by
  have wire := (frame).reg_at v j
  change ((G).registeredPlace ((G).regAddress v j).1).1 = (axis) ((frame).regPort v j) at wire
  have number : ((G).registeredPlace ((G).regAddress v j).1).1 =
      (S x).formalWire ((G).regTip v j).val := by
    simp only [registeredPlace,regAddress,Equiv.symm_apply_apply]
    rfl
  apply (S x).pin.injective
  rw [formalIncidence,Equiv.apply_symm_apply]
  exact Prod.ext (wire.symm.trans number) ((ori).reg v j).symm

theorem joint_pure_port (j : Fin ((G).pureArity v)) (b : Bool) :
    (⟨(site),(frame).purePort v j b⟩ : Σ u,(S x).I u) = (S x).formalIncidence ((G).pairEnd v j b) := by
  have wire := (frame).pure_at v j b
  change ((G).purePlace ((G).pureAddress v j b).1).1 = (axis) ((frame).purePort v j b) at wire
  have number : ((G).purePlace ((G).pureAddress v j b).1).1 =
      (S x).formalWire ((G).pairEnd v j b) := by
    simp only [purePlace,pureAddress,Equiv.symm_apply_apply]
    rfl
  apply (S x).pin.injective
  rw [formalIncidence,Equiv.apply_symm_apply]
  exact Prod.ext (wire.symm.trans number) ((ori).pure v j b).symm

theorem joint_register_digit (j : Fin ((G).regArity v)) (i : (S x).I (site))
    (hit : (S x).formalIncidence ((G).regTip v j).val = ⟨(site),i⟩)
    (z : ∀ i,(carrier) i) :
    (((key) z).1 j).val =
      ((digits) z i ((S x).formalSlot ((G).regTip v j).val)).val := by
  have hp := packets.joint_register_port A choice live layout degree purePositive x v j
  have port : (frame).regPort v j = i := eq_of_heq (Sigma.mk.inj (hp.trans hit)).2
  have slot : ((G).registeredPlace ((G).regAddress v j).1).2 =
      (S x).formalSlot ((G).regTip v j).val := by
    simp only [registeredPlace,regAddress,Equiv.symm_apply_apply]
    rfl
  rw [← port,← slot]
  rfl

theorem joint_first_digit (j : Fin ((G).pureArity v)) (i : (S x).I (site))
    (hit : (S x).formalIncidence ((G).pairEnd v j false) = ⟨(site),i⟩)
    (z : ∀ i,(carrier) i) :
    (((key) z).2.1 j).val =
      ((digits) z i ((S x).formalSlot ((G).pairEnd v j false))).val := by
  have hp := packets.joint_pure_port A choice live layout degree purePositive x v j false
  have port : (frame).purePort v j false = i := eq_of_heq (Sigma.mk.inj (hp.trans hit)).2
  have slot : ((G).purePlace ((G).pureAddress v j false).1).2 =
      (S x).formalSlot ((G).pairEnd v j false) := by
    simp only [purePlace,pureAddress,Equiv.symm_apply_apply]
    rfl
  rw [← port,← slot]
  rfl

theorem joint_last_digit (j : Fin ((G).pureArity v)) (i : (S x).I (site))
    (hit : (S x).formalIncidence ((G).pairEnd v j true) = ⟨(site),i⟩)
    (z : ∀ i,(carrier) i) :
    (((key) z).2.2 j).val =
      ((digits) z i ((S x).formalSlot ((G).pairEnd v j true))).val := by
  have hp := packets.joint_pure_port A choice live layout degree purePositive x v j true
  have port : (frame).purePort v j true = i := eq_of_heq (Sigma.mk.inj (hp.trans hit)).2
  have slot : ((G).purePlace ((G).pureAddress v j true).1).2 =
      (S x).formalSlot ((G).pairEnd v j true) := by
    simp only [purePlace,pureAddress,Equiv.symm_apply_apply]
    rfl
  rw [← port,← slot]
  rfl

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
