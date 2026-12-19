import Holant.ManyLogicalBundle
import Holant.SixSplit
import Holant.ChannelRankStratum

/-! The physical joint Gram of the first copy of a bent channel power,
and positive definite single-leg marginals on its compressed space. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Cook.Directed Channel Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {X Z : Type} [Fintype X] [Fintype Z]

omit [Fintype Z] in
theorem gateGram_unshuffle (M : Channel.Op (X × X)) :
    gateRealign M * (gateRealign M)ᴴ = unshuffle M * (unshuffle M)ᴴ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Fintype.sum_equiv (Equiv.prodComm X X) _ _ (fun _ => rfl)

theorem gateGram_expand [DecidableEq Z] (A : Matrix X Z ℂ) (ha : Aᴴ * A = 1)
    (M : Channel.Op (Z × Z)) :
    let N := Channel.expand (A ⊗ₖ A) (shuffle M)
    gateRealign N * (gateRealign N)ᴴ = Channel.expand (paired A A) (M * Mᴴ) := by
  dsimp only
  rw [gateGram_unshuffle, unshuffle_expand, unshuffle_shuffle, expand_star,
    expand_mul (paired_isometry ha)]

omit [Fintype Z] in
theorem gram_left (T : Four X) :
    left (diagramMatrix T * (diagramMatrix T)ᴴ) =
      ((flatten (Marginal.split T))ᴴ * flatten (Marginal.split T))ᵀ := by
  ext a b
  simp only [left, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, diagramMatrix,
    Matrix.transpose_apply, flatten, Marginal.split, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype Z] in
theorem gram_right (T : Four X) :
    right (diagramMatrix T * (diagramMatrix T)ᴴ) = left (splitJoint T) := by
  ext a b
  simp only [right, left, splitJoint, choi, ofTensor, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, diagramMatrix, Marginal.split]
  rw [Finset.sum_comm]
  exact Fintype.sum_equiv (Equiv.prodComm X X) _ _ (fun _ => rfl)

omit [Fintype Z] in
theorem gram_left_posDef [DecidableEq X] [Nonempty X] {T : Four X} (h : unitalTensor T) :
    (left (diagramMatrix T * (diagramMatrix T)ᴴ)).PosDef := by
  let M := flatten (Marginal.split T)
  have he : closePair X * M = 1 := by
    ext i j
    rw [closePair_mul, Matrix.one_apply]
    simpa only [M, flatten, Matrix.of_apply, Marginal.split, eq_comm] using h j i
  rw [gram_left]
  apply Matrix.PosDef.transpose
  have hc : 0 < (Fintype.card X : ℂ) := Nat.cast_pos.mpr Fintype.card_pos
  have hg := left_inverse_bound _ _ he hc closePair_norm
  have hpd := (Matrix.PosDef.one (n := X) (R := ℂ)).smul (inv_pos.mpr hc)
  exact sub_add_cancel (Mᴴ * M) ((Fintype.card X : ℂ)⁻¹ • (1 : Channel.Op X)) ▸
    (hpd.posSemidef_add (sub_nonneg.mpr hg).posSemidef)

omit [Fintype Z] in
theorem gram_right_posDef [DecidableEq X] [Nonempty X] {T : Four X} (h : unitalTensor T) :
    (right (diagramMatrix T * (diagramMatrix T)ᴴ)).PosDef := by
  rw [gram_right]
  have hc : 0 < (Fintype.card X : ℂ) := Nat.cast_pos.mpr Fintype.card_pos
  have hg := unital_left_gap h
  have hpd := (Matrix.PosDef.one (n := X) (R := ℂ)).smul (inv_pos.mpr hc)
  exact sub_add_cancel (left (splitJoint T)) ((Fintype.card X : ℂ)⁻¹ • (1 : Channel.Op X)) ▸
    (hpd.posSemidef_add (sub_nonneg.mpr hg).posSemidef)

theorem rank_expand [DecidableEq Z] {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)
    (R : Channel.Op Z) : (Channel.expand A R).rank = R.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h : (Channel.expand Aᴴ (Channel.expand A R)).rank ≤ (Channel.expand A R).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    rwa [expand_pull ha R] at h

end Holant.Many
