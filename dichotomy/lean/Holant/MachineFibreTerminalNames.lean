import Holant.MachineFibrePortDigitRead
import Holant.MachineTerminalDynamicCarrier
import Holant.PackedTerminalFibreRead

/-! Read the original input letter selected by a compact solver key.
The carrier, joint word, and every local incidence use one book. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Tour Oracle.Book Oracle.Chart Matrix Physical PhysicalLayout Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {X Y D : Type} [Fintype D] [Nonempty D] {enc : X → Word} {code : Y → Word}
  {S : X → Data D} {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K}
  {a b d : ℕ} [NeZero a] [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (K w.1)}
  {Q : ∀ w : HeadRequest S,Fin b → Fin a → Matrix (D × D) (D × D) (K w.1)}
  (A : JointFrame.Aligned d ((wireIndex S).inspect enc) (e.pull Sigma.fst) P Q)
  (choice : ∀ x,(S x).C → Fin b) (live : ∀ x c,P ⟨x,c⟩ (choice x c) ≠ 0)
  (layout : ∀ x,BondLayout (S x) a)
  (degree : ∀ x i,(layout x).degree i = formalJointDegree A choice live x i)
  (purePositive : ∀ x i,(layout x).IsPure i → 0 < (layout x).degree i)
  (labels : ∀ x,Fin ((layout x).layout.regBook.entries.length) → Type)
  [∀ x i,Fintype (labels x i)]
  (packet : ∀ x i,labels x i → Relay.Label (Fin ((layout x).layout.regDegree i)) (S x).K)
  (r : Y → X) (v : ∀ y,Fin (PhysicalLayout.vertexCount (d := S (r y))))
  (key : ∀ y,(((layout (r y)).layout).skeleton (S (r y)).K (labels (r y)) (packet (r y))).Key (v y))

local notation "G" => (fun y => BondLayout.layout (layout (r y)))
local notation "shapeCoord" => (fun y => jointCoordinates A choice live layout degree purePositive (r y))
local notation "carrierCoord" => (fun y => sectorSlotCoordinates A choice live layout degree purePositive (r y))
local notation "W" => (fun y => PhysicalLayout.sectorWiring (G y) (packet (r y)) (shapeCoord y))
local notation "ori" => (fun y => PhysicalLayout.sectorWiring_oriented (G y) (packet (r y)) (shapeCoord y))
local notation "C" => (fun y => PhysicalLayout.sectorWiring (G y) (packet (r y)) (carrierCoord y))
local notation "co" => (fun y => PhysicalLayout.sectorWiring_oriented (G y) (packet (r y)) (carrierCoord y))
local notation "B" => (fun y => PhysicalLayout.skeleton (G y) (Data.K (S (r y))) (labels (r y)) (packet (r y)))

omit [NeZero a] in
theorem InputData.read_joint_names (data : InputData enc S) (reads : BondLayout.Reads enc layout)
    (selected : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) choice)
    (hr : Computes code (fun y => enc (r y))) (hv : Counts code (fun y => (v y).val))
    (registered : Positions code (fun y => Source.order (B y).reg (v y)) (fun y => (key y).1))
    (left : Positions code (fun y => (B y).leftOrder (v y)) (fun y => (key y).2.1))
    (right : Positions code (fun y => (B y).rightOrder (v y)) (fun y => (key y).2.2)) :
    Read code (fun y => (S (r y)).nodes) (fun y => vertex (v y)) ∧
      Read code (fun y => functions ((S (r y)).pos (vertex (v y)))
        (fun _ => Book.fixed (Fin (Fintype.card D))))
        (fun y i => A.sectors.padLetter ⟨r y,edge (S (r y)).pin (vertex (v y)) i⟩
          (choice (r y) (edge (S (r y)).pin (vertex (v y)) i))
          (((C y).coordinates (co y) (v y)).symm (key y) i)) := by
  let node := reads.physical.vertexRead r hr hv
  refine ⟨node,?_⟩
  have ports := (data.read r hr).pos id (fun y => vertex (v y)) (.identity _) node
  apply Book.tabulate ports
  intro Z src s port hs hp
  let t := r ∘ s
  let n (z : Z) := vertex (v (s z))
  let wire (z : Z) := edge (S (t z)).pin (n z) (port z)
  let head (z : Z) : HeadRequest S := ⟨t z,wire z⟩
  let j (z : Z) := choice (t z) (wire z)
  let jlive (z : Z) : P (head z) (j z) ≠ 0 := live (t z) (wire z)
  let zcarrier (z : Z) := ((C (s z)).coordinates (co (s z)) (v (s z))).symm (key (s z)) (port z)
  let zword (z : Z) := ((W (s z)).coordinates (ori (s z)) (v (s z))).symm (key (s z)) (port z)
  have hr' := hr.read s hs
  have hn := node.read s hs
  obtain ⟨wireRead,_⟩ := data.pin t n port hr' hn hp
  have headRead : Computes src (fun z => (wireIndex S).inspect enc (head z)) :=
    (wireIndex S).call hr' (Book.listed (data.wires.read t hr') wireRead)
  have chosen : Tests src j := (data.head_sector selected).read head headRead
  have shape := A.read_selectedShape head j jlive headRead (chosen.number Fin.val)
  have wordEq (z : Z) : (A.books (j z)).letters ⟨head z,jlive z⟩ (zcarrier z) = zword z := by
    have h := (W (s z)).coordinates_symm_reindex (ori (s z))
      (fun wire => (A.books (choice (t z) wire)).letters ⟨⟨t z,wire⟩,live (t z) wire⟩)
      (v (s z)) (key (s z)) (port z)
    exact h
  have digit (i : Fin a) : Counts src
      (fun z => ((A.books (j z)).letters ⟨head z,jlive z⟩ (zcarrier z) i).val) := by
    have formal := data.formal_port_end t n port (fun _ => i) hr' hn hp (.const _ i.val)
    have read := read_port_digit A choice live layout degree purePositive labels packet t
      (fun z => v (s z)) (fun z => key (s z)) port i reads hr'
      (hv.read s hs) formal (registered.read s hs) (left.read s hs) (right.read s hs)
    exact read.cong fun z => congrArg (fun w => (w i).val) (wordEq z).symm
  exact A.read_carrierLetter_of_digits head j jlive zcarrier headRead chosen shape digit

end Holant.Channel.Filtration.Data
