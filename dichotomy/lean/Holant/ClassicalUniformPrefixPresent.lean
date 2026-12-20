import Holant.ClassicalHilbertGram
import Holant.ClassicalSpread

/-! Isometric support inclusions can be absorbed into the physical slot
coordinates before forming a padded presentation. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Mixing
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y A B C D E F : Type}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

omit [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq F] in
theorem padded_expand_slots (L : Matrix A E ℂ) (M : Matrix C F ℂ) (R : Op (E × F)) :
    padded B D (expand (L ⊗ₖ M) R) =
      expand ((L ⊗ₖ (1 : Op B)) ⊗ₖ (M ⊗ₖ (1 : Op D))) (padded B D R) := by
  have oneExpand : expand (1 : Op (B × D)) (1 : Op (B × D)) = 1 := by
    simp [Channel.expand]
  have initial : expand (L ⊗ₖ M) R ⊗ₖ (1 : Op (B × D)) =
      expand ((L ⊗ₖ M) ⊗ₖ (1 : Op (B × D))) (R ⊗ₖ (1 : Op (B × D))) := by
    rw [expand_pair,oneExpand]
  unfold padded
  simp only [Matrix.one_kronecker_one]
  rw [initial,
    Slot.Spread.reorder _ _ (weave A B C D) (weave E B F D)]
  have inclusion :
      (((L ⊗ₖ M) ⊗ₖ (1 : Op (B × D))).submatrix
        (weave A B C D) (weave E B F D)) =
      (L ⊗ₖ (1 : Op B)) ⊗ₖ (M ⊗ₖ (1 : Op D)) := by
    ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,b'⟩,⟨f,d'⟩⟩
    change (L a e * M c f) * (1 : Op (B × D)) (b,d) (b',d') =
      (L a e * (1 : Op B) b b') * (M c f * (1 : Op D) d d')
    simp only [Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [inclusion]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
omit [DecidableEq A] [DecidableEq C] [DecidableEq E] [DecidableEq F] in
theorem present_expand_slots (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ)
    (L : Matrix A E ℂ) (M : Matrix C F ℂ) (R : Op (E × F)) :
    present U V (expand (L ⊗ₖ M) R) =
      present (U * (L ⊗ₖ (1 : Op B))) (V * (M ⊗ₖ (1 : Op D))) R := by
  rw [present,padded_expand_slots,expand_comp,← Matrix.mul_kronecker_mul,present]

omit [Fintype X] [Fintype Y] [Fintype E] [DecidableEq X] [DecidableEq Y] [DecidableEq C] [DecidableEq E] in
theorem joint_absorb_right (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ)
    (L : Matrix C E ℂ) :
    joint U V * (((1 : Op A) ⊗ₖ L) ⊗ₖ (1 : Op (B × D))) =
      joint U (V * (L ⊗ₖ (1 : Op D))) := by
  unfold joint
  have inclusion :
      (((1 : Op (A × B)) ⊗ₖ (L ⊗ₖ (1 : Op D))).submatrix
        (weave A C B D) (weave A E B D)) =
      (((1 : Op A) ⊗ₖ L) ⊗ₖ (1 : Op (B × D))) := by
    ext ⟨⟨a,c⟩,⟨b,d⟩⟩ ⟨⟨a',e⟩,⟨b',d'⟩⟩
    change (1 : Op (A × B)) (a,b) (a',b') * (L c e * (1 : Op D) d d') =
      ((1 : Op A) a a' * L c e) * (1 : Op (B × D)) (b,d) (b',d')
    simp only [Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [← inclusion,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,
    Matrix.mul_one]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
omit [DecidableEq C] [DecidableEq E] in
theorem present_joint_expand_right {Z G H : Type}
    [Fintype Z] [Fintype G] [Fintype H] [DecidableEq Z] [DecidableEq G] [DecidableEq H]
    (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ)
    (W : Matrix Z (G × H) ℂ) (L : Matrix C E ℂ) (R : Op ((A × E) × G)) :
    present (joint U V) W (expand (((1 : Op A) ⊗ₖ L) ⊗ₖ (1 : Op G)) R) =
      present (joint U (V * (L ⊗ₖ (1 : Op D)))) W R := by
  rw [present_expand_slots,joint_absorb_right,Matrix.one_kronecker_one,Matrix.mul_one]

end Holant.Pauli.Slot.Hilbert
