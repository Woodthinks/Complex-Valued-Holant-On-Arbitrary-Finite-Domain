import Holant.MachineFibreJointCoordinates
import Holant.MachineTerminalJointAlignment

/-! The physical fibre coordinates are the searched joint coordinates
of the same sector frame. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Chart Matrix PhysicalLayout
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

def sectorSlotCoordinates (x : X) (wire : (S x).C) :
    Oracle.Chart.SectorCarrier (A.sectors.size ⟨x,wire⟩ (choice x wire)) ≃
      (layout x).layout.SlotWord wire :=
  ((A.books (choice x wire)).letters ⟨⟨x,wire⟩,live x wire⟩).trans
    (jointCoordinates A choice live layout degree purePositive x wire)

def slotFrameU (x : X) (wire : (S x).C) :
    Matrix D ((layout x).layout.SlotWord wire) (K x) :=
  ((A.books (choice x wire)).U ⟨⟨x,wire⟩,live x wire⟩).submatrix id
    (jointCoordinates A choice live layout degree purePositive x wire).symm

def slotFrameV (x : X) (wire : (S x).C) :
    Matrix ((layout x).layout.SlotWord wire) D (K x) :=
  ((A.books (choice x wire)).V ⟨⟨x,wire⟩,live x wire⟩).submatrix
    (jointCoordinates A choice live layout degree purePositive x wire).symm id

omit [Nonempty D] [NeZero a] [NeZero b] in
/-- Both matrices use the enumeration stored in `A.sectors`; the
coordinate change contains no new numerical gauge. -/
theorem sectorSlotCoordinates_frame (x : X) (wire : (S x).C) :
    A.sectors.U ⟨x,wire⟩ (choice x wire) =
        (slotFrameU A choice live layout degree purePositive x wire).submatrix id
          (sectorSlotCoordinates A choice live layout degree purePositive x wire) ∧
    A.sectors.V ⟨x,wire⟩ (choice x wire) =
        (slotFrameV A choice live layout degree purePositive x wire).submatrix
          (sectorSlotCoordinates A choice live layout degree purePositive x wire) id := by
  let state : JointFrame.Book.Active (fun h => P h (choice x wire)) := ⟨⟨x,wire⟩,live x wire⟩
  let book := A.books (choice x wire)
  let coords := jointCoordinates A choice live layout degree purePositive x wire
  constructor
  · ext a b
    exact congrArg (book.U state a) (coords.symm_apply_apply ((book.letters state) b)).symm
  · ext a b
    exact congrArg (fun w => book.V state w b) (coords.symm_apply_apply ((book.letters state) a)).symm

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem slotFrame_project (x : X) (wire : (S x).C) :
    slotFrameU A choice live layout degree purePositive x wire *
        slotFrameV A choice live layout degree purePositive x wire =
      P ⟨x,wire⟩ (choice x wire) := by
  erw [slotFrameU,slotFrameV,Matrix.submatrix_mul_equiv,
    ((A.books (choice x wire)).fit ⟨⟨x,wire⟩,live x wire⟩).project,Matrix.submatrix_id_id]

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem slotFrame_inverse (x : X) (wire : (S x).C) :
    slotFrameV A choice live layout degree purePositive x wire *
        slotFrameU A choice live layout degree purePositive x wire = 1 := by
  let coords := jointCoordinates A choice live layout degree purePositive x wire
  let state : JointFrame.Book.Active (fun h => P h (choice x wire)) := ⟨⟨x,wire⟩,live x wire⟩
  let book := A.books (choice x wire)
  change (book.V state * book.U state).submatrix coords.symm coords.symm = 1
  erw [(book.fit state).inverse,Matrix.submatrix_one_equiv]

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem slotFrameU_entry (x : X) (wire : (S x).C) (a : D)
    (word : (layout x).layout.SlotWord wire) :
    slotFrameU A choice live layout degree purePositive x wire a word =
      A.sectors.U ⟨x,wire⟩ (choice x wire) a
        ((sectorSlotCoordinates A choice live layout degree purePositive x wire).symm word) := by
  have h := (sectorSlotCoordinates_frame A choice live layout degree purePositive x wire).1
  have entry := congrFun (congrFun h a)
    ((sectorSlotCoordinates A choice live layout degree purePositive x wire).symm word)
  simpa using entry.symm

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem slotFrameV_entry (x : X) (wire : (S x).C) (a : D)
    (word : (layout x).layout.SlotWord wire) :
    slotFrameV A choice live layout degree purePositive x wire word a =
      A.sectors.V ⟨x,wire⟩ (choice x wire)
        ((sectorSlotCoordinates A choice live layout degree purePositive x wire).symm word) a := by
  have h := (sectorSlotCoordinates_frame A choice live layout degree purePositive x wire).2
  have entry := congrFun (congrFun h
    ((sectorSlotCoordinates A choice live layout degree purePositive x wire).symm word)) a
  simpa using entry.symm

omit [Nonempty D] [NeZero a] [NeZero b] in
/-- The registered book entry names the same digit in the selected
joint word and in the physical fibre word. -/
theorem registered_coordinate (x : X)
    (i : Fin ((layout x).layout.regBook.entries.length))
    (word : JointFrame.ShapeWord (jointShape A choice live x ((layout x).layout.registeredPlace i).1)) :
    let G := (layout x).layout
    let reg := G.regBook.order.symm i
    let port : G.ActiveOn (G.registeredPlace i).1 := ⟨reg.val,Or.inl reg.property,rfl⟩
    ((jointCoordinates A choice live layout degree purePositive x (G.registeredPlace i).1 word) port).val =
      (word (G.registeredPlace i).2).val := by
  exact jointCoordinates_val A choice live layout degree purePositive x _ word _

end Holant.Channel.Filtration.Data
