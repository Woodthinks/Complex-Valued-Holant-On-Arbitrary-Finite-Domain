import Holant.MachineFibrePortKey
import Holant.MachineFibreJointGauge

/-! The solver key and the inverse joint word give the same digit at
each compact registered or pure incidence. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Chart Matrix PhysicalLayout Quadratic.Mixed.WeylNetwork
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
theorem key_registered_joint_digit (v : Fin (PhysicalLayout.vertexCount (d := S x)))
    (key : ((G).skeleton (S x).K labels packet).Key v) (j : Fin ((G).regArity v)) :
    let word := ((W).coordinates ori v).symm key
    (word ((W).regPort v j) ((G).registeredPlace ((G).regAddress v j).1).2).val = (key.1 j).val := by
  have eq := (W).coordinates_symm_register ori v key j
  have digit := jointCoordinates_val A choice live layout degree purePositive x _
    (((W).coordinates ori v).symm key ((W).regPort v j))
    ((G).registeredSlot _ ((G).regAddress v j).1 ((W).reg_at v j))
  exact digit.symm.trans (congrArg Fin.val eq.symm)

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem key_first_joint_digit (v : Fin (PhysicalLayout.vertexCount (d := S x)))
    (key : ((G).skeleton (S x).K labels packet).Key v) (j : Fin ((G).pureArity v)) :
    let word := ((W).coordinates ori v).symm key
    (word ((W).purePort v j false) ((G).purePlace ((G).pureAddress v j false).1).2).val =
      (key.2.1 j).val := by
  have eq := (W).coordinates_symm_first ori v key j
  have digit := jointCoordinates_val A choice live layout degree purePositive x _
    (((W).coordinates ori v).symm key ((W).purePort v j false))
    ((G).pureSlot _ ((G).pureAddress v j false).1 ((W).pure_at v j false))
  exact digit.symm.trans (congrArg Fin.val eq.symm)

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem key_last_joint_digit (v : Fin (PhysicalLayout.vertexCount (d := S x)))
    (key : ((G).skeleton (S x).K labels packet).Key v) (j : Fin ((G).pureArity v)) :
    let word := ((W).coordinates ori v).symm key
    (word ((W).purePort v j true) ((G).purePlace ((G).pureAddress v j true).1).2).val =
      (key.2.2 j).val := by
  have eq := (W).coordinates_symm_last ori v key j
  have digit := jointCoordinates_val A choice live layout degree purePositive x _
    (((W).coordinates ori v).symm key ((W).purePort v j true))
    ((G).pureSlot _ ((G).pureAddress v j true).1 ((W).pure_at v j true))
  exact digit.symm.trans (congrArg Fin.val eq.symm)

end Holant.Channel.Filtration.Data
