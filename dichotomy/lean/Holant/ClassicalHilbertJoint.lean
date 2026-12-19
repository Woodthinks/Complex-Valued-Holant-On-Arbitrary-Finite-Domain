import Holant.ClassicalHilbert

/-!
# Joining two observed positions

A product of factor embeddings regroups into a single embedding with
the product spectator. The matrix-wire inclusion is multiplicative
after the same permutation of the four matrix indices.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Hilbert

open Mixing

variable {X Y A B C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {U : Matrix X (A × B) ℂ} {V : Matrix Y (C × D) ℂ}

def joint (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ) :
    Matrix (X × Y) ((A × C) × (B × D)) ℂ :=
  (U ⊗ₖ V).submatrix id (weave A C B D)

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem joint_iso (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (joint U V)ᴴ * joint U V = 1 := by
  rw [joint,Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ id _
    Function.bijective_id,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    hu,hv,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq C] in
theorem joint_action (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ) (R : Op (A × C)) :
    Slot.action (joint U V) R = expand (U ⊗ₖ V) (padded B D R) := by
  rw [action_apply,joint]
  have he : padded B D R =
      (R ⊗ₖ (1 : Op (B × D))).submatrix (weave A C B D).symm (weave A C B D).symm := by
    rw [padded,Matrix.one_kronecker_one]
    rfl
  have ht := Spread.reorder (U ⊗ₖ V) (padded B D R) (Equiv.refl _) (weave A C B D)
  rw [he,Matrix.submatrix_submatrix,Equiv.symm_comp_self,Matrix.submatrix_id_id] at ht
  rw [he]
  exact ht.symm

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq C] in
theorem joint_pair (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ) (R : Op A) (T : Op C) :
    Slot.action (joint U V) (R ⊗ₖ T) = Slot.action U R ⊗ₖ Slot.action V T := by
  rw [joint_action,Slot.Array.padded_pair,expand_pair]
  rfl

omit [Fintype X] [Fintype Y] in
theorem raw_joint (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ) :
    (raw (joint U V)).submatrix (weave X X Y Y) (weave A A C C) =
      (raw U ⊗ₖ raw V) := by
  ext ⟨⟨x,u⟩,⟨y,v⟩⟩ ⟨⟨a,r⟩,⟨c,s⟩⟩
  change (raw (joint U V)).col ((a,c),(r,s)) ((x,y),(u,v)) =
    (raw U).col (a,r) (x,u) * (raw V).col (c,s) (y,v)
  have he : Splitting.unit ((a,c),(r,s)) = Splitting.unit (a,r) ⊗ₖ Splitting.unit (c,s) := by
    rw [Splitting.unit,Splitting.unit,Splitting.unit,Matrix.single_kronecker_single,one_mul]
  rw [column,column,column,he,joint_pair]
  rfl

omit [Fintype X] [Fintype Y] in
theorem lift_joint (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ) :
    (lift (joint U V)).submatrix (weave X X Y Y) (weave A A C C) =
      (lift U ⊗ₖ lift V) := by
  have he : factor (B × D) = factor B * factor D := by
    rw [factor,factor,factor,Fintype.card_prod,Nat.cast_mul,Real.sqrt_mul (by positivity),
      Complex.ofReal_mul,mul_inv]
  rw [lift,lift,lift,Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply,raw_joint,Matrix.smul_kronecker,
    Matrix.kronecker_smul,smul_smul,he]

end Slot.Hilbert

end Holant.Pauli

