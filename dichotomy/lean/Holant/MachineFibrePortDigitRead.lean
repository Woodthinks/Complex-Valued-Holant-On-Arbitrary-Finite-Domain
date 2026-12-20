import Holant.MachineFibrePortDigit
import Holant.MachineFibreDigitRead

/-! Read the requested joint-word digit from a solver key at a real
input incidence. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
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
  (port : ∀ y,(S (r y)).I (vertex (v y))) (slot : Fin a)

local notation "G" => (fun y => BondLayout.layout (layout (r y)))
local notation "coord" => (fun y => jointCoordinates A choice live layout degree purePositive (r y))
local notation "W" => (fun y => PhysicalLayout.sectorWiring (G y) (packet (r y)) (coord y))
local notation "ori" => (fun y => PhysicalLayout.sectorWiring_oriented (G y) (packet (r y)) (coord y))
local notation "t" => (fun y => formalPortEnd (S (r y)) (vertex (v y)) (port y) slot)
local notation "B" => (fun y => PhysicalLayout.skeleton (G y) (Data.K (S (r y))) (labels (r y)) (packet (r y)))

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem read_retained_port_digit (reads : BondLayout.Reads enc layout)
    (hr : Computes code (fun y => enc (r y))) (hv : Counts code (fun y => (v y).val))
    (ht : Tape code (fun _ => endCode) t)
    (hk : Positions code (fun y => Source.order (B y).reg (v y)) (fun y => (key y).1))
    (retained : ∀ y,(G y).retained (t y).1) :
    Counts code (fun y => (((W y).coordinates (ori y) (v y)).symm (key y) (port y) slot).val) := by
  let owner (y : Y) : (S (r y)).formalOwner (t y) = vertex (v y) := by
    simp [formalOwner,formalPortEnd_incidence]
  let j (y : Y) := (G y).registerPosition (v y) (t y) (retained y) (owner y)
  have pos : Counts code (fun y => (j y).val) :=
    reads.physical.registerPosition_read r v t retained owner hr hv ht
  have ordinal := hk id j (.identity _) pos
  have size : Counts code (fun y => (G y).regDegree ((G y).regAddress (v y) (j y)).1) := by
    have all := reads.degree r (fun y => (t y).1) hr ht.fst
    apply all.cong
    intro y
    have tip : ((G y).regTip (v y) (j y)).val = t y := (G y).registerPosition_tip (v y) (t y) (retained y) (owner y)
    simp [regDegree,regAddress,tip]
    rfl
  have bounded (y : Y) : (G y).regDegree ((G y).regAddress (v y) (j y)).1 ≤ d := by
    have tip : ((G y).regTip (v y) (j y)).val = t y := (G y).registerPosition_tip (v y) (t y) (retained y) (owner y)
    simp only [regDegree,regAddress,Equiv.symm_apply_apply,tip]
    change (layout (r y)).degree (t y).1 ≤ d
    rw [degree]
    exact formalJointDegree_le A choice live (r y) (t y).1
  have digit := finiteDigit_read (fun y => (key y).1 (j y)) size ordinal bounded
  exact digit.cong fun y => (registered_port_digit A choice live layout degree purePositive
    (r y) (labels (r y)) (packet (r y)) (v y) (key y) (port y) slot (retained y)).symm

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem read_pure_port_digit (reads : BondLayout.Reads enc layout)
    (hr : Computes code (fun y => enc (r y)))
    (ht : Tape code (fun _ => endCode) t)
    (left : Positions code (fun y => (B y).leftOrder (v y)) (fun y => (key y).2.1))
    (right : Positions code (fun y => (B y).rightOrder (v y)) (fun y => (key y).2.2))
    (pure : ∀ y,(G y).pure (t y).1) (side : Bool)
    (sideEq : ∀ y,((G y).purePosition (t y) (pure y)).2 = side) :
    Counts code (fun y => (((W y).coordinates (ori y) (v y)).symm (key y) (port y) slot).val) := by
  let q (y : Y) := (G y).purePosition (t y) (pure y)
  let same (y : Y) : (q y).1.1 = v y :=
    ((G y).purePosition_port (coord y) (packet (r y)) (v y) (port y) slot (pure y)).1
  let j (y : Y) : Fin ((G y).pureArity (v y)) :=
    cast (congrArg (fun w => Fin ((G y).pureArity w)) (same y)) (q y).1.2
  have positions := reads.physical.purePosition_read r t pure hr ht
  have cast_value (y : Y) {u w : Fin (PhysicalLayout.vertexCount (d := S (r y)))}
      (h : u = w) (k : Fin ((G y).pureArity u)) :
      k.val = (cast (congrArg (fun z => Fin ((G y).pureArity z)) h) k).val := by
    subst w
    rfl
  have pos : Counts code (fun y => (j y).val) :=
    positions.2.1.cong (fun y => cast_value y (same y) (q y).1.2)
  cases side
  · have ordinal := left id j (.identity _) pos
    have digit : Counts code (fun y => ((key y).2.1 (j y)).val) := by
      simpa [Fibre.leftOrder] using ordinal
    exact digit.cong fun y => by
      have eq := pure_port_digit A choice live layout degree purePositive (r y)
        (labels (r y)) (packet (r y)) (v y) (key y) (port y) slot (pure y)
      simpa [j,q,sideEq y] using eq.symm
  · have ordinal := right id j (.identity _) pos
    have digit : Counts code (fun y => ((key y).2.2 (j y)).val) := by
      simpa [Fibre.rightOrder] using ordinal
    exact digit.cong fun y => by
      have eq := pure_port_digit A choice live layout degree purePositive (r y)
        (labels (r y)) (packet (r y)) (v y) (key y) (port y) slot (pure y)
      simpa [j,q,sideEq y] using eq.symm

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem read_port_digit (reads : BondLayout.Reads enc layout)
    (hr : Computes code (fun y => enc (r y))) (hv : Counts code (fun y => (v y).val))
    (ht : Tape code (fun _ => endCode) t)
    (registered : Positions code (fun y => Source.order (B y).reg (v y)) (fun y => (key y).1))
    (left : Positions code (fun y => (B y).leftOrder (v y)) (fun y => (key y).2.1))
    (right : Positions code (fun y => (B y).rightOrder (v y)) (fun y => (key y).2.2)) :
    Counts code (fun y => (((W y).coordinates (ori y) (v y)).symm (key y) (port y) slot).val) := by
  have testReg : Tests code (fun y => (G y).retained (t y).1) :=
    reads.physical.retained r (fun y => (t y).1) hr ht.fst
  have testPure : Tests code (fun y => (G y).pure (t y).1) :=
    reads.physical.pure r (fun y => (t y).1) hr ht.fst
  apply Builds.cases (fun y => (G y).retained (t y).1) testReg
  · exact read_retained_port_digit A choice live layout degree purePositive labels packet
      (r ∘ Subtype.val) (fun y => v y.val) (fun y => key y.val) (fun y => port y.val) slot reads
      (hr.read Subtype.val (.identity _)) (hv.read Subtype.val (.identity _))
      (ht.read Subtype.val (.identity _)) (registered.read Subtype.val (.identity _)) Subtype.property
  · have pureTest := testPure.read (fun y : {y // ¬(G y).retained (t y).1} => y.val) (.identity _)
    apply Builds.cases (fun y : {y // ¬(G y).retained (t y).1} => (G y.val).pure (t y.val).1) pureTest
    · let idx (y : {y : {y // ¬(G y).retained (t y).1} // (G y.val).pure (t y.val).1}) := y.val.val
      have pure (y : {y : {y // ¬(G y).retained (t y).1} // (G y.val).pure (t y.val).1}) :
          (G (idx y)).pure (t (idx y)).1 := y.property
      have sides := reads.physical.purePosition_read (r ∘ idx) (fun y => t (idx y)) pure
        (hr.read idx (.identity _)) (ht.read idx (.identity _))
      have sideTest : Tests _ (fun y => ((G (idx y)).purePosition (t (idx y)) (pure y)).2 = true) :=
        sides.2.2.map (· = true)
      apply Builds.cases _ sideTest
      · exact read_pure_port_digit A choice live layout degree purePositive labels packet
          (r ∘ idx ∘ Subtype.val) (fun y => v (idx y.val)) (fun y => key (idx y.val))
          (fun y => port (idx y.val)) slot reads (hr.read _ (.identity _)) (ht.read _ (.identity _))
          (left.read _ (.identity _)) (right.read _ (.identity _)) (fun y => pure y.val) true Subtype.property
      · exact read_pure_port_digit A choice live layout degree purePositive labels packet
          (r ∘ idx ∘ Subtype.val) (fun y => v (idx y.val)) (fun y => key (idx y.val))
          (fun y => port (idx y.val)) slot reads (hr.read _ (.identity _)) (ht.read _ (.identity _))
          (left.read _ (.identity _)) (right.read _ (.identity _)) (fun y => pure y.val) false
          (fun y => Bool.eq_false_iff.mpr y.property)
    · refine (Unary.const _ 0).cong ?_
      intro y
      let y₀ := y.val.val
      let word := ((W y₀).coordinates (ori y₀) (v y₀)).symm (key y₀) (port y₀)
      have absent : ¬((G y₀).retained (t y₀).1 ∨ (G y₀).pure (t y₀).1) :=
        not_or.mpr ⟨y.val.property,y.property⟩
      have eq := jointCoordinates_symm_digit A choice live layout degree purePositive (r y₀)
        (edge (S (r y₀)).pin (vertex (v y₀)) (port y₀)) (coord y₀ _ word) slot
      have undo := (coord y₀ (edge (S (r y₀)).pin (vertex (v y₀)) (port y₀))).symm_apply_apply word
      dsimp only [formalPortEnd] at absent
      simp only [jointSlotDigit,dite_eq_right absent] at eq
      exact eq.symm.trans (congrArg Fin.val (congrFun undo slot))
end Holant.Channel.Filtration.Data
