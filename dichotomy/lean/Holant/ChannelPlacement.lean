import Holant.ChannelCoefficients

/-!
# Placement on three and four wires

The maps below place a return on any designated pair, leaving the
remaining wires straight. Their blocks are ordinary one-position
embeddings. Closing the shared wire gives the trace contraction.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {ι : Type} {β : ι → Type} {τX : Tag β X} {τY : Tag β Y} {τZ : Tag β Z} {τW : Tag β W}

def across (X Y Z : Type) : ((X × Y) × Z) ≃ ((X × Z) × Y) :=
  ((Equiv.prodAssoc X Y Z).trans ((Equiv.refl X).prodCongr (Equiv.prodComm Y Z))).trans
    (Equiv.prodAssoc X Z Y).symm

theorem across_layout (a : Tag β X) (b : Tag β Y) (c : Tag β Z) :
    Arrange ((a.pair b).pair c) ((a.pair c).pair b) (across X Y Z) :=
  .seq (.seq (.assoc a b c) (.parallel (.same _) (.swap _ _))) (.inverse (.assoc _ _ _))

def weave (X Y Z W : Type) : ((X × Y) × (Z × W)) ≃ ((X × Z) × (Y × W)) :=
  (((Equiv.prodAssoc (X × Y) Z W).symm).trans ((across X Y Z).prodCongr (Equiv.refl W))).trans
    (Equiv.prodAssoc (X × Z) Y W)

theorem weave_layout (a : Tag β X) (b : Tag β Y) (c : Tag β Z) (d : Tag β W) :
    Arrange ((a.pair b).pair (c.pair d)) ((a.pair c).pair (b.pair d)) (weave X Y Z W) :=
  .seq (.seq (.inverse (.assoc _ _ _)) (.parallel (across_layout _ _ _) (.same _))) (.assoc _ _ _)

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def firstThird (Y : Type) [DecidableEq Y] (A : Op (X × Z)) :
    Op ((X × Y) × Z) :=
  (A ⊗ₖ (1 : Op Y)).submatrix (across X Y Z) (across X Y Z)

def lastTwo (X : Type) [DecidableEq X] (B : Op (Y × Z)) :
    Op ((X × Y) × Z) :=
  ((1 : Op X) ⊗ₖ B).submatrix (Equiv.prodAssoc X Y Z) (Equiv.prodAssoc X Y Z)

def onFirstPair (A : Op (X × Y)) : Op ((X × X) × (Y × Y)) :=
  (A ⊗ₖ (1 : Op (X × Y))).submatrix (weave X X Y Y) (weave X X Y Y)

def onSecondPair (A : Op (X × Y)) : Op ((X × X) × (Y × Y)) :=
  ((1 : Op (X × Y)) ⊗ₖ A).submatrix (weave X X Y Y) (weave X X Y Y)

omit [DecidableEq X] [DecidableEq Z] in
theorem firstThird_block (A : Op (X × Z)) (i j : Z) :
    block (firstThird Y A) i j = block A i j ⊗ₖ (1 : Op Y) := rfl

omit [DecidableEq Y] [DecidableEq Z] in
theorem lastTwo_block (B : Op (Y × Z)) (i j : Z) :
    block (lastTwo X B) i j = (1 : Op X) ⊗ₖ block B i j := rfl

theorem onFirstPair_block (A : Op (X × Y)) (i j k l : Y) :
    block (onFirstPair A) (i,k) (j,l) =
      if k = l then block A i j ⊗ₖ (1 : Op X) else 0 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change A (a,i) (c,j) * (1 : Op (X × Y)) (b,k) (d,l) = _
  by_cases h : k = l
  · simp [h,Matrix.one_apply,block]
  · simp [h]

theorem onSecondPair_block (A : Op (X × Y)) (i j k l : Y) :
    block (onSecondPair A) (i,k) (j,l) =
      if i = j then (1 : Op X) ⊗ₖ block A k l else 0 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change (1 : Op (X × Y)) (a,i) (c,j) * A (b,k) (d,l) = _
  by_cases h : i = j
  · simp [h,Matrix.one_apply,block]
  · simp [h]

variable [Fintype X] [Fintype Y] [Fintype Z]
variable {R : TypedReturns β}

theorem tangent_firstThird (τY : Tag β Y) {A : Op (X × Z)}
    (ha : A ∈ R.lie (τX.pair τZ)) : firstThird Y A ∈ R.lie ((τX.pair τY).pair τZ) :=
  R.ordered (across_layout τX τY τZ) (R.onLeft τY ha)

theorem tangent_lastTwo (τX : Tag β X) {B : Op (Y × Z)}
    (hb : B ∈ R.lie (τY.pair τZ)) : lastTwo X B ∈ R.lie ((τX.pair τY).pair τZ) :=
  R.ordered (.assoc τX τY τZ) (R.onRight τX hb)

theorem tangent_onFirstPair {A : Op (X × Y)} (ha : A ∈ R.lie (τX.pair τY)) :
    onFirstPair A ∈ R.lie ((τX.pair τX).pair (τY.pair τY)) :=
  R.ordered (weave_layout τX τX τY τY) (R.onLeft _ ha)

theorem tangent_onSecondPair {A : Op (X × Y)} (ha : A ∈ R.lie (τX.pair τY)) :
    onSecondPair A ∈ R.lie ((τX.pair τX).pair (τY.pair τY)) :=
  R.ordered (weave_layout τX τX τY τY) (R.onRight _ ha)

omit [DecidableEq Z] in
theorem trace_pair (A : Op (X × Z)) (B : Op (Y × Z)) :
    left (firstThird Y A * lastTwo X B) =
      ∑ i, ∑ j, block A i j ⊗ₖ block B j i := by
  simp only [block_left,block_mul,firstThird_block,lastTwo_block,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul]

end Holant.Channel.Mixing