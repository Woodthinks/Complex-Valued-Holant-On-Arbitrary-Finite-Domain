import Holant.MachineFibrePortIdentity

/-! Identify the requested physical incidence digit with the solver key
entry located by the compact layout. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Chart Matrix Physical PhysicalLayout Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {X D : Type} [Fintype D] [Nonempty D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K} {a b d : ℕ} [NeZero a] [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (K w.1)}
  {Q : ∀ w : HeadRequest S,Fin b → Fin a → Matrix (D × D) (D × D) (K w.1)}
  (A : JointFrame.Aligned d ((wireIndex S).inspect enc) (e.pull Sigma.fst) P Q)
  (choice : ∀ x,(S x).C → Fin b) (live : ∀ x c,P ⟨x,c⟩ (choice x c) ≠ 0)
  (layout : ∀ x,BondLayout (S x) a)
  (degree : ∀ x i,(layout x).degree i = formalJointDegree A choice live x i)
  (purePositive : ∀ x i,(layout x).IsPure i → 0 < (layout x).degree i)
  (x : X) (labels : Fin ((layout x).layout.regBook.entries.length) → Type)
  [∀ i,Fintype (labels i)]
  (packet : ∀ i,labels i → Relay.Label (Fin ((layout x).layout.regDegree i)) (S x).K)

local notation "G" => (BondLayout.layout (layout x))
local notation "coord" => (jointCoordinates A choice live layout degree purePositive x)
local notation "W" => (PhysicalLayout.sectorWiring G packet coord)
local notation "ori" => (PhysicalLayout.sectorWiring_oriented G packet coord)

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem registered_port_digit (v : Fin (PhysicalLayout.vertexCount (d := S x)))
    (key : ((G).skeleton (S x).K labels packet).Key v) (port : (S x).I (vertex v)) (slot : Fin a)
    (retained : (G).retained (formalPortEnd (S x) (vertex v) port slot).1) :
    let t := formalPortEnd (S x) (vertex v) port slot
    let j := (G).registerPosition v t retained (by simp [t,formalOwner,formalPortEnd_incidence])
    ((((W).coordinates ori v).symm key) port slot).val = (key.1 j).val := by
  let t := formalPortEnd (S x) (vertex v) port slot
  let owner : (S x).formalOwner t = vertex v := by simp [t,formalOwner,formalPortEnd_incidence]
  let j := (G).registerPosition v t retained owner
  have digit := key_registered_joint_digit A choice live layout degree purePositive x labels packet v key j
  have ep : (W).regPort v j = port := (G).registerPosition_port coord packet v port slot retained
  have tip : ((G).regTip v j).val = t := (G).registerPosition_tip v t retained owner
  have place : ((G).registeredPlace ((G).regAddress v j).1).2 = slot := by
    simp [registeredPlace,regAddress,tip,t,formalPortEnd,slotOnWire_place]
  rw [ep,place] at digit
  exact digit

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem pure_port_digit (v : Fin (PhysicalLayout.vertexCount (d := S x)))
    (key : ((G).skeleton (S x).K labels packet).Key v) (port : (S x).I (vertex v)) (slot : Fin a)
    (pure : (G).pure (formalPortEnd (S x) (vertex v) port slot).1) :
    let t := formalPortEnd (S x) (vertex v) port slot
    let q := (G).purePosition t pure
    let same : q.1.1 = v := ((G).purePosition_port coord packet v port slot pure).1
    let j : Fin ((G).pureArity v) := cast (congrArg (fun w => Fin ((G).pureArity w)) same) q.1.2
    ((((W).coordinates ori v).symm key) port slot).val =
      if q.2 then (key.2.2 j).val else (key.2.1 j).val := by
  let t := formalPortEnd (S x) (vertex v) port slot
  let q := (G).purePosition t pure
  have same : q.1.1 = v := ((G).purePosition_port coord packet v port slot pure).1
  have portEq := ((G).purePosition_port coord packet v port slot pure).2
  have placeEq : ((G).purePlace ((G).pureAddress q.1.1 q.1.2 q.2).1).2 = slot := by
    have address : (G).pureAddress q.1.1 q.1.2 q.2 = (G).pureEndAddress t pure :=
      (G).pureWiring.apply_symm_apply ((G).pureEndAddress t pure)
    rw [address]
    simp [purePlace,pureEndAddress,t,formalPortEnd,slotOnWire_place]
  have read (u : Fin (PhysicalLayout.vertexCount (d := S x))) (j : Fin ((G).pureArity u))
      (side : Bool) (eq : u = v)
      (atPort : (⟨vertex u,(W).purePort u j side⟩ : Σ w,(S x).I w) = ⟨vertex v,port⟩)
      (atSlot : ((G).purePlace ((G).pureAddress u j side).1).2 = slot) :
      let k : Fin ((G).pureArity v) := cast (congrArg (fun w => Fin ((G).pureArity w)) eq) j
      ((((W).coordinates ori v).symm key) port slot).val =
        if side then (key.2.2 k).val else (key.2.1 k).val := by
    subst u
    have ep : (W).purePort v j side = port := eq_of_heq (Sigma.mk.inj_iff.mp atPort).2
    cases side
    · have digit := key_first_joint_digit A choice live layout degree purePositive x labels packet v key j
      rw [ep,atSlot] at digit
      exact digit
    · have digit := key_last_joint_digit A choice live layout degree purePositive x labels packet v key j
      rw [ep,atSlot] at digit
      exact digit
  exact read q.1.1 q.1.2 q.2 same portEq placeEq

end Holant.Channel.Filtration.Data
