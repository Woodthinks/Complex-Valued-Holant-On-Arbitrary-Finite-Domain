import Holant.ChannelBound
import Holant.ChannelDiagram
import Holant.Sandwich

/-!
# Uniform spectral gaps for unital four-port tensors

The contraction of the last two positions is the identity. It furnishes a
scaled isometric left inverse on each of the first two one-position cuts.
Both lower bounds are uniform, even before passing to the limit of the powers.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Gauge Unitary

variable [DecidableEq X] [DecidableEq Y]

omit [DecidableEq Y] in
theorem left_inverse_bound (A : Matrix Y X ℂ) (L : Matrix X Y ℂ) (h : L * A = 1)
    {c : ℂ} (hc : 0 < c) (hs : L * Lᴴ = c • (1 : Op X)) :
    c⁻¹ • (1 : Op X) ≤ Aᴴ * A := by
  let B := A - c⁻¹ • Lᴴ
  have hz : L * B = 0 := by
    rw [show B = A - c⁻¹ • Lᴴ from rfl, Matrix.mul_sub, Matrix.mul_smul, hs, h,
      inv_smul_smul₀ hc.ne', sub_self]
  have hstar : Aᴴ * Lᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h, Matrix.conjTranspose_one]
  have hstar' : star c⁻¹ = c⁻¹ := IsSelfAdjoint.of_nonneg (inv_nonneg.mpr hc.le)
  have he : Bᴴ * B = Aᴴ * A - c⁻¹ • (1 : Op X) := by
    conv => lhs; arg 1; unfold B
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hstar',
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.smul_mul, hz, smul_zero,
      sub_zero, show B = A - c⁻¹ • Lᴴ from rfl, Matrix.mul_sub, Matrix.mul_smul, hstar]
  exact sub_nonneg.mp (he ▸ (Matrix.posSemidef_conjTranspose_mul_self B).nonneg)

omit [DecidableEq Y] in
theorem gram_gap (A : Matrix Y X ℂ) {d : ℂ} (h : d • (1 : Op X) ≤ Aᴴ * A) :
    d • (A * Aᴴ) ≤ A * Aᴴ * (A * Aᴴ) := by
  have hp := (sub_nonneg.mpr h).posSemidef.mul_mul_conjTranspose_same A
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc (A * Aᴴ)] at hp
  exact sub_nonneg.mp hp.nonneg

def closePair (X : Type) [DecidableEq X] : Matrix X (X × X × X) ℂ :=
  Matrix.of fun i j => if i = j.1 ∧ j.2.1 = j.2.2 then 1 else 0

theorem closePair_norm : closePair X * (closePair X)ᴴ = (Fintype.card X : ℂ) • (1 : Op X) := by
  ext i j
  simp [closePair, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_and, ite_mul,
    mul_ite, eq_comm]

omit [DecidableEq Y] [Fintype Y] in
theorem closePair_mul (A : Matrix (X × X × X) Y ℂ) (i : X) (j : Y) :
    (closePair X * A) i j = ∑ c, A (i,c,c) j := by
  simp [closePair, Matrix.mul_apply, Fintype.sum_prod_type, ite_and, ite_mul]

def companion (t : Marginal.Tensor K X Y) : Matrix (K × Y) X ℂ :=
  Matrix.of fun a i => star (t a.1 i a.2)

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem left_companion (t : Marginal.Tensor K X Y) :
    left (choi (ofTensor t)) = (companion t)ᴴ * companion t := by
  ext i j
  simp only [left, choi, ofTensor, companion, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_star, Fintype.sum_prod_type]
  exact Finset.sum_comm

def splitJoint (T : Four X) : Op (X × X × X) := choi (ofTensor (Marginal.split T))

def unitalTensor (T : Four X) : Prop :=
  ∀ a b, ∑ c, T (Cover.args a b c c) = if a = b then 1 else 0

theorem unital_gram_gap [Nonempty X] {T : Four X} (ht : unitalTensor T) :
    (Fintype.card X : ℂ)⁻¹ • splitJoint T ≤ splitJoint T * splitJoint T := by
  have hc : 0 < (Fintype.card X : ℂ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [splitJoint, choi_flatten]
  apply gram_gap
  apply left_inverse_bound _ (closePair X) _ hc closePair_norm
  ext i j
  rw [closePair_mul, Matrix.one_apply]
  simpa only [flatten, Matrix.of_apply, Marginal.split, eq_comm] using ht j i

theorem unital_left_gap [Nonempty X] {T : Four X} (ht : unitalTensor T) :
    (Fintype.card X : ℂ)⁻¹ • (1 : Op X) ≤ left (splitJoint T) := by
  have hc : 0 < (Fintype.card X : ℂ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [splitJoint, left_companion]
  apply left_inverse_bound _ (closePair X) _ hc closePair_norm
  ext i j
  rw [closePair_mul, Matrix.one_apply]
  simp only [companion, Matrix.of_apply, Marginal.split, ← star_sum, ht i j, apply_ite star, star_one,
    star_zero]

omit [DecidableEq X] in
theorem splitJoint_positive (T : Four X) : (splitJoint T).PosSemidef := choi_pos _

omit [DecidableEq X] in
theorem splitJoint_rank (T : Four X) : (right (splitJoint T)).rank = (diagramMatrix T).rank := by
  let B := (diagramMatrix T)ᵀ.submatrix (Equiv.prodComm X X) (Equiv.refl (X × X))
  have hb : right (splitJoint T) = B * Bᴴ := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [splitJoint, right, choi, ofTensor, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, B, Matrix.submatrix_apply,
      Matrix.transpose_apply, Equiv.prodComm_apply, Equiv.refl_apply, diagramMatrix, Marginal.split]
    exact Finset.sum_comm
  rw [hb, Matrix.rank_self_mul_conjTranspose]
  unfold B
  rw [Matrix.rank_submatrix, Matrix.rank_transpose]

omit [DecidableEq X] in
theorem sand_mono (A : Op X) {R S : Op X} (h : R ≤ S) : sand A R ≤ sand A S := by
  have hp := (sub_nonneg.mpr h).posSemidef.mul_mul_conjTranspose_same A
  rw [Matrix.mul_sub, Matrix.sub_mul] at hp
  exact sub_nonneg.mp hp.nonneg

theorem diagonalize {R : Op X} (h : R.PosSemidef) :
    ∃ (U : Rot X) (p : X → ℂ), sand U.val R = diagonal p := by
  refine ⟨star h.isHermitian.eigenvectorUnitary, fun i => (h.isHermitian.eigenvalues i : ℂ), ?_⟩
  have he := h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [conjStarAlgAut_apply] at he
  exact he

/-- A general version of the gap, with an arbitrary diagonalizing basis of
the second marginal. -/
theorem pass_gap {R : Op (X × Y)} (h : Passes R) (hR : R.PosSemidef)
    {d e : ℂ} (hd : 0 ≤ d) (hgap : d • R ≤ R * R) (he : e • (1 : Op X) ≤ left R)
    (V : Rot Y) (q : Y → ℂ) (hr : sand V.val (right R) = diagonal q)
    (j : Y) (hne : q j ≠ 0) : d * e ≤ trace R * q j := by
  obtain ⟨U, p, hl⟩ := diagonalize (left_pos hR)
  let W := pairRot U V
  have hg := sand_mono W.val hgap
  rw [sand_scale, sand_mul] at hg
  have hf := sand_mono U.val he
  rw [sand_scale, sand_one, hl] at hf
  have hf' (i : X) : e ≤ p i := by
    have hf'' : 0 ≤ (diagonal p - e • (1 : Op X)) i i :=
      (sub_nonneg.mpr hf).posSemidef.diag_nonneg
    simpa using sub_nonneg.mp hf''
  rw [← trace_sand W]
  exact pass_bound (passes_sand h U V) (hR.mul_mul_conjTranspose_same W.val)
    ((left_sand U V R).trans hl) ((right_sand U V R).trans hr) hd hg hf' j hne

theorem unital_gap [Nonempty X] {T : Four X} (ht : unitalTensor T)
    (hp : Marginal.Pass (Marginal.split T))
    (V : Rot (X × X)) (q : X × X → ℂ)
    (hr : sand V.val (right (splitJoint T)) = diagonal q)
    (j : X × X) (hne : q j ≠ 0) :
    (Fintype.card X : ℂ)⁻¹ * (Fintype.card X : ℂ)⁻¹ ≤ trace (splitJoint T) * q j :=
  pass_gap ((passes_choi_iff _).mpr hp) (splitJoint_positive T) (inv_nonneg.mpr (Nat.cast_nonneg _))
    (unital_gram_gap ht) (unital_left_gap ht) V q hr j hne

end Holant.Channel