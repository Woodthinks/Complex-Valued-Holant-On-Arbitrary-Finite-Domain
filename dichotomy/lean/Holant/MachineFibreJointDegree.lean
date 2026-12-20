import Holant.MachineFibrePhysicalPackets
import Holant.MachineFibreBondLayout
import Holant.MachineTerminalJointWordRead

/-! The degree of a formal fibre slot is the degree of that very slot
in the joint frame selected at its physical wire. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Chart Oracle.Tour Matrix PhysicalLayout
open scoped Classical

variable {X D : Type} [Fintype D] [Nonempty D]
  {enc : X → Word} {S : X → Data D} {K : X → Type} [∀ x,Field (K x)]
  {e : Oracle.Index K} {a b d : ℕ} [NeZero a] [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (K w.1)}
  {Q : ∀ w : HeadRequest S,Fin b → Fin a → Matrix (D × D) (D × D) (K w.1)}
  (A : JointFrame.Aligned d ((wireIndex S).inspect enc) (e.pull Sigma.fst) P Q)
  (choice : ∀ x,(S x).C → Fin b)
  (live : ∀ x c,P ⟨x,c⟩ (choice x c) ≠ 0)

def formalJointDegree (x : X) (i : Fin ((S x).formalSize a)) : ℕ :=
  let place := formalPlace (S x) i
  (A.selectedShape ⟨x,place.1⟩ (choice x place.1) (live x place.1) place.2).val

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem formalJointDegree_le (x : X) (i : Fin ((S x).formalSize a)) :
    formalJointDegree A choice live x i ≤ d :=
  Nat.le_of_lt_succ ((A.selectedShape ⟨x,(formalPlace (S x) i).1⟩
    (choice x (formalPlace (S x) i).1) (live x (formalPlace (S x) i).1)
    (formalPlace (S x) i).2).isLt)

omit [Nonempty D] [NeZero a] [NeZero b] in
/-- Zero shape entries are exactly the absent terminal slots. -/
theorem formalJointDegree_positive_iff {p : X → ℕ} [∀ x,CharP (K x) (p x)]
    (large : ∀ x,d < p x) (x : X) (i : Fin ((S x).formalSize a)) :
    0 < formalJointDegree A choice live x i ↔
      Q ⟨x,(formalPlace (S x) i).1⟩ (choice x (formalPlace (S x) i).1)
        (formalPlace (S x) i).2 ≠ 0 := by
  let place := formalPlace (S x) i
  let head : HeadRequest S := ⟨x,place.1⟩
  let j := choice x place.1
  let state : JointFrame.Book.Active (fun w => P w j) := ⟨head,live x place.1⟩
  let t := (A.books j).shape state
  have fit := (A.books j).fit state
  have rank := fit.slot_rank place.2 (JointFrame.shape_unit (K x) (large x) t place.2)
  change 0 < (t place.2).val ↔ Q head j place.2 ≠ 0
  constructor
  · intro positive zero
    rw [zero,Matrix.rank_zero] at rank
    nlinarith
  · intro nonzero
    by_contra notPositive
    have zero : (t place.2).val = 0 := Nat.eq_zero_of_not_pos notPositive
    apply nonzero
    rw [fit.slots place.2]
    have z : (A.books j).shape state place.2 = 0 := Fin.ext zero
    simp [JointFrame.shapeSlot,z]

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem formalJointDegree_rank {p : X → ℕ} [∀ x,CharP (K x) (p x)]
    (large : ∀ x,d < p x) (x : X) (i : Fin ((S x).formalSize a)) :
    (Q ⟨x,(formalPlace (S x) i).1⟩ (choice x (formalPlace (S x) i).1)
      (formalPlace (S x) i).2).rank = (formalJointDegree A choice live x i) ^ 2 := by
  let place := formalPlace (S x) i
  let head : HeadRequest S := ⟨x,place.1⟩
  let j := choice x place.1
  let state : JointFrame.Book.Active (fun w => P w j) := ⟨head,live x place.1⟩
  exact ((A.books j).fit state).slot_rank place.2
    (JointFrame.shape_unit (K x) (large x) ((A.books j).shape state) place.2)

omit [Nonempty D] in
theorem InputData.read_formalJointDegree (data : InputData enc S)
    (selected : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) choice)
    {Y : Type} {code : Y → Word} (r : Y → X)
    (i : ∀ y,Fin ((S (r y)).formalSize a))
    (hr : Computes code (fun y => enc (r y))) (hi : Counts code (fun y => (i y).val)) :
    Counts code (fun y => formalJointDegree A choice live (r y) (i y)) := by
  let _ : Nonempty (Fin a) := ⟨⟨0,NeZero.pos a⟩⟩
  let _ : Nonempty (Fin b) := ⟨⟨0,NeZero.pos b⟩⟩
  let place (y : Y) := formalPlace (S (r y)) (i y)
  have wire : Read code (fun y => (S (r y)).wires) (fun y => (place y).1) :=
    Book.at_slot (data.wires.read r hr) (fun y => (finProdFinEquiv.symm (i y)).1)
      (hi.div (.const _ a))
  have slot : Tape code (fun _ => Tape.number) (fun y => (place y).2) := hi.mod (.const _ a)
  have names := Book.lookup (data.wires.read r hr) (selected.read r hr) wire
  have chosen : Tests code (fun y => choice (r y) (place y).1) := Book.known names
  have head : Computes code (fun y => (wireIndex S).inspect enc ⟨r y,(place y).1⟩) :=
    (wireIndex S).call hr (Book.listed (data.wires.read r hr) wire)
  have shapes := A.read_selectedShape (fun y => ⟨r y,(place y).1⟩)
    (fun y => choice (r y) (place y).1) (fun y => live (r y) (place y).1)
    head (chosen.number Fin.val)
  have pos : Tests code (fun y => (place y).2) :=
    Known.finite fun j => (slot.finite.eq (.const _ j.val)).iff (fun _ => Fin.ext_iff.symm)
  exact (shapes.map₂ pos (fun s i => (s i).val)).number id

omit [Nonempty D] in
/-- A physical matching whose degrees are read from the joint frame
provides the full compact-fibre layout reader. -/
theorem BondLayout.reads_of_jointDegree (data : InputData enc S)
    (selected : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) choice)
    (layout : ∀ x,BondLayout (S x) a)
    (degree : ∀ x i,(layout x).degree i = formalJointDegree A choice live x i)
    (bond : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
      (s t : ∀ y,FormalEnd (S (r y)) a),
      Computes code (fun y => enc (r y)) → Tape code (fun _ => endCode) s →
      Tape code (fun _ => endCode) t → Tests code (fun y => (layout (r y)).bond (s y) (t y))) :
    BondLayout.Reads enc layout where
  input := data
  bond := bond
  degree r i hr hi := (data.read_formalJointDegree A choice live selected r i hr hi).cong
    (fun y => (degree (r y) (i y)).symm)

end Holant.Channel.Filtration.Data
