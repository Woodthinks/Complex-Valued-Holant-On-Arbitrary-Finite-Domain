import Holant.ClassicalUniformPrefixSpectatorBlocks
import Holant.ClassicalUniformPrefixPresentedSupport
import Holant.ClassicalUniformPrefixPresent

/-! Composition of a physical chart with a support isometry
commutes with the Hilbert--Schmidt embedding. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Mixing Change
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y Z A B C D J G H : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype J] [Fintype G] [Fintype H]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] [DecidableEq J] [DecidableEq G] [DecidableEq H]
  (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ)
  (W : Matrix Z (G × H) ℂ)

omit [Fintype X] [DecidableEq X] in
theorem lift_nested (L : Matrix A J ℂ) :
    lift (U * (L ⊗ₖ (1 : Op B))) = lift U * paired L L := by
  rw [lift,lift,Matrix.smul_mul]
  refine congrArg (factor B • ·) ?_
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨R,rfl⟩ := pack.surjective v
  rw [← Matrix.mulVec_mulVec,paired_expand,applied,applied,action_apply,action_apply,
    ← expand_comp,expand_pair]
  simp [Channel.expand]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem lift_spectator (L : Matrix (A × C) J ℂ) (T : Op (J × J)) :
    (expand (lift (joint U V * (L ⊗ₖ (1 : Op (B × D))))) T).submatrix
        (weave X X Y Y) (weave X X Y Y) =
      expand (lift U ⊗ₖ lift V) (expand (spectatorEmbedding L) T) := by
  rw [lift_nested,← expand_comp,Slot.Spread.reorder _ _ (weave X X Y Y) (weave A A C C),
    lift_joint,Slot.Spread.reorder _ _ (weave A A C C) (Equiv.refl _)]
  rfl

omit [Fintype J] [DecidableEq X] in
theorem composed_iso (iso : Uᴴ * U = 1) (L : Matrix A J ℂ) (h : Lᴴ * L = 1) :
    (U * (L ⊗ₖ (1 : Op B)))ᴴ * (U * (L ⊗ₖ (1 : Op B))) = 1 := by
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,iso,Matrix.mul_one,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h,Matrix.conjTranspose_one,
    Matrix.one_mul,Matrix.one_kronecker_one]

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq A] [DecidableEq C] [DecidableEq J] in
theorem present_spectator (L : Matrix (A × C) J ℂ) (R : Op (J × G)) :
    present (joint U V) W (expand (L ⊗ₖ (1 : Op G)) R) =
    present (joint U V * (L ⊗ₖ (1 : Op (B × D)))) W R := by
  rw [present_expand_slots,Matrix.one_kronecker_one,Matrix.mul_one]

end Holant.Pauli.Slot.Hilbert
