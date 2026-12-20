import Holant.MachineFibreJointDegree
import Holant.PackedPhysicalFibreWiring

/-! Reindex the selected joint word into the retained and pure slots of
the same physical fibre. Zero shape entries contribute one placeholder. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Chart Matrix PhysicalLayout
open scoped Classical

variable {D : Type} {a : ℕ} {s : Data D} (B : BondLayout s a)

theorem BondLayout.active_iff (purePositive : ∀ i,B.IsPure i → 0 < B.degree i)
    (i : Fin (s.formalSize a)) :
    B.layout.retained i ∨ B.layout.pure i ↔ 0 < B.degree i := by
  change (0 < B.degree i ∧ ¬B.IsPure i) ∨ B.IsPure i ↔ 0 < B.degree i
  constructor
  · rintro (⟨h,_⟩|h)
    · exact h
    · exact purePositive i h
  · intro h
    by_cases pure : B.IsPure i
    · exact Or.inr pure
    · exact Or.inl ⟨h,pure⟩

variable {X : Type} [Fintype D] [Nonempty D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K} {b d : ℕ} [NeZero a] [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (K w.1)}
  {Q : ∀ w : HeadRequest S,Fin b → Fin a → Matrix (D × D) (D × D) (K w.1)}
  (A : JointFrame.Aligned d ((wireIndex S).inspect enc) (e.pull Sigma.fst) P Q)
  (choice : ∀ x,(S x).C → Fin b) (live : ∀ x c,P ⟨x,c⟩ (choice x c) ≠ 0)
  (layout : ∀ x,BondLayout (S x) a)

def jointShape (x : X) (wire : (S x).C) : JointFrame.Shape (Fin a) d :=
  A.selectedShape ⟨x,wire⟩ (choice x wire) (live x wire)

/-- This equivalence preserves the numerical order of every real slot. -/
def jointCoordinates
    (degree : ∀ x i,(layout x).degree i = formalJointDegree A choice live x i)
    (purePositive : ∀ x i,(layout x).IsPure i → 0 < (layout x).degree i)
    (x : X) (wire : (S x).C) :
    JointFrame.ShapeWord (jointShape A choice live x wire) ≃ (layout x).layout.SlotWord wire := by
  apply (layout x).layout.shapedSlots wire (fun i => ((jointShape A choice live x wire) i).val)
  · exact (layout x).active_iff (purePositive x)
  · intro i sameWire
    change _ = (layout x).degree i
    rw [degree x i,← sameWire]
    rfl

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem jointCoordinates_val
    (degree : ∀ x i,(layout x).degree i = formalJointDegree A choice live x i)
    (purePositive : ∀ x i,(layout x).IsPure i → 0 < (layout x).degree i)
    (x : X) (wire : (S x).C) (word : JointFrame.ShapeWord (jointShape A choice live x wire))
    (i : (layout x).layout.ActiveOn wire) :
    ((jointCoordinates A choice live layout degree purePositive x wire word) i).val =
      (word (formalPlace (S x) i.val).2).val := by
  rfl

omit [Nonempty D] [NeZero a] [NeZero b] in
/-- Looking up an actual physical slot in the inverse coordinate map
returns the same digit held by the compact fibre. -/
theorem jointCoordinates_symm_val
    (degree : ∀ x i,(layout x).degree i = formalJointDegree A choice live x i)
    (purePositive : ∀ x i,(layout x).IsPure i → 0 < (layout x).degree i)
    (x : X) (wire : (S x).C) (word : (layout x).layout.SlotWord wire)
    (i : (layout x).layout.ActiveOn wire) :
    (((jointCoordinates A choice live layout degree purePositive x wire).symm word)
      (formalPlace (S x) i.val).2).val = (word i).val := by
  have value := jointCoordinates_val A choice live layout degree purePositive x wire
    ((jointCoordinates A choice live layout degree purePositive x wire).symm word) i
  simpa only [Equiv.apply_symm_apply] using value.symm

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem jointCoordinates_zero_val
    (degree : ∀ x i,(layout x).degree i = formalJointDegree A choice live x i)
    (purePositive : ∀ x i,(layout x).IsPure i → 0 < (layout x).degree i)
    (x : X) (wire : (S x).C) (word : (layout x).layout.SlotWord wire) (i : Fin a)
    (zero : ((jointShape A choice live x wire) i).val = 0) :
    (((jointCoordinates A choice live layout degree purePositive x wire).symm word) i).val = 0 := by
  have bound := (((jointCoordinates A choice live layout degree purePositive x wire).symm word) i).isLt
  simp only [zero] at bound
  omega

def slotOnWire (s : Data D) (wire : s.C) (slot : Fin a) : Fin (s.formalSize a) :=
  (formalPlaceEquiv s a).symm (wire,slot)

omit [Fintype D] [Nonempty D] [NeZero a] in
theorem slotOnWire_place (s : Data D) (wire : s.C) (slot : Fin a) :
    formalPlace s (slotOnWire s wire slot) = (wire,slot) :=
  (formalPlaceEquiv s a).apply_symm_apply (wire,slot)

/-- Read a real physical slot, supplying zero for the dimension-one
placeholder of an absent slot. -/
def jointSlotDigit (x : X) (wire : (S x).C) (word : (layout x).layout.SlotWord wire)
    (slot : Fin a) : ℕ :=
  let i := slotOnWire (S x) wire slot
  if h : (layout x).layout.retained i ∨ (layout x).layout.pure i then
    (word ⟨i,h,congrArg Prod.fst (slotOnWire_place (S x) wire slot)⟩).val
  else 0

omit [Nonempty D] [NeZero a] [NeZero b] in
theorem jointCoordinates_symm_digit
    (degree : ∀ x i,(layout x).degree i = formalJointDegree A choice live x i)
    (purePositive : ∀ x i,(layout x).IsPure i → 0 < (layout x).degree i)
    (x : X) (wire : (S x).C) (word : (layout x).layout.SlotWord wire) (slot : Fin a) :
    (((jointCoordinates A choice live layout degree purePositive x wire).symm word) slot).val =
      jointSlotDigit layout x wire word slot := by
  let i := slotOnWire (S x) wire slot
  have place : formalPlace (S x) i = (wire,slot) := slotOnWire_place (S x) wire slot
  by_cases active : (layout x).layout.retained i ∨ (layout x).layout.pure i
  · let k : (layout x).layout.ActiveOn wire := ⟨i,active,congrArg Prod.fst place⟩
    have value := jointCoordinates_symm_val A choice live layout degree purePositive x wire word k
    have loc : (formalPlace (S x) k.val).2 = slot := congrArg Prod.snd place
    have value' := value
    rw [loc] at value'
    unfold jointSlotDigit
    rw [dite_eq_left active]
    exact value'
  · have zeroDegree : (layout x).degree i = 0 := Nat.eq_zero_of_not_pos fun h =>
      active (((layout x).active_iff (purePositive x) i).mpr h)
    have zeroShape : ((jointShape A choice live x wire) slot).val = 0 := by
      have h := degree x i
      simp only [formalJointDegree,place] at h
      exact h.symm.trans zeroDegree
    rw [jointCoordinates_zero_val A choice live layout degree purePositive x wire word slot zeroShape]
    simp [jointSlotDigit,i,active]

end Holant.Channel.Filtration.Data
