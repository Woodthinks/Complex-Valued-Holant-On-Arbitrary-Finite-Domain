import Holant.Rotation
import Holant.MatchedMarginal

/-! The two-sided marginal polynomial is invariant under independent unitary
coordinates on the three entire bundles, including the traced bundle. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel

open Matrix Gauge
open scoped Kronecker

variable {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K]

def sand (A R : Op X) : Op X := A * R * Aᴴ

theorem sand_tensor (A P : Op X) (B Q : Op Y) :
    sand (A ⊗ₖ B) (P ⊗ₖ Q) = sand A P ⊗ₖ sand B Q := by
  rw [sand, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  rfl

theorem sand_scale (A P : Op X) (c : ℂ) :
    sand A (c • P) = c • sand A P := by
  rw [sand, Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem sand_sum (A : Op X) (P : K → Op X) :
    sand A (∑ k, P k) = ∑ k, sand A (P k) := by
  simp only [sand, Finset.mul_sum, Finset.sum_mul]

variable [DecidableEq X] [DecidableEq Y]

theorem rot_left (U : Rot X) : U.valᴴ * U.val = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.property

theorem rot_right (U : Rot X) : U.val * U.valᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.property

theorem sand_one (U : Rot X) : sand U.val 1 = 1 := by
  rw [sand,mul_one,rot_right]

theorem trace_sand (U : Rot X) (P : Op X) : trace (sand U.val P) = trace P := by
  rw [sand, Matrix.trace_mul_comm, ← mul_assoc, rot_left, one_mul]

theorem sand_mul (U : Rot X) (P Q : Op X) :
    sand U.val (P * Q) = sand U.val P * sand U.val Q := by
  unfold sand
  rw [← mul_assoc, ← mul_assoc, mul_assoc (U.val * P) U.valᴴ,
    ← mul_assoc U.valᴴ, rot_left, one_mul]

def pairRot (U : Rot X) (V : Rot Y) : Rot (X × Y) :=
  ⟨U.val ⊗ₖ V.val,Matrix.mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose,conjTranspose_kronecker,← mul_kronecker_mul,rot_right,rot_right,
      one_kronecker_one])⟩

omit [DecidableEq Y] [Fintype Y] in
theorem block_sum (R : Op (X × Y)) : R =
    ∑ x : X, ∑ i : X, (Matrix.of fun a b => if a = x ∧ b = i then (1 : ℂ) else 0) ⊗ₖ
      Matrix.of fun y j => R (x,y) (i,j) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [Matrix.sum_apply, ite_mul,ite_and]

theorem left_sand (U : Rot X) (V : Rot Y) (R : Op (X × Y)) :
    left (sand (pairRot U V).val R) = sand U.val (left R) := by
  change left (sand (U.val ⊗ₖ V.val) R) = _
  rw [block_sum R]
  simp only [sand_sum, left_sum, sand_tensor, left_tensor, trace_sand, sand_scale]

theorem right_sand (U : Rot X) (V : Rot Y) (R : Op (X × Y)) :
    right (sand (pairRot U V).val R) = sand V.val (right R) := by
  change right (sand (U.val ⊗ₖ V.val) R) = _
  rw [block_sum R]
  simp only [sand_sum, right_sum, sand_tensor, right_tensor, trace_sand, sand_scale]

theorem passes_sand {R : Op (X × Y)} (h : Passes R) (U : Rot X) (V : Rot Y) :
    Passes (sand (pairRot U V).val R) := by
  have hl : sand (pairRot U V).val (left R ⊗ₖ (1 : Op Y)) =
      left (sand (pairRot U V).val R) ⊗ₖ (1 : Op Y) := by
    rw [left_sand]
    exact (sand_tensor _ _ _ _).trans (by rw [sand_one])
  have hr : sand (pairRot U V).val ((1 : Op X) ⊗ₖ right R) =
      (1 : Op X) ⊗ₖ right (sand (pairRot U V).val R) := by
    rw [right_sand]
    exact (sand_tensor _ _ _ _).trans (by rw [sand_one])
  rw [passes_iff, ← hl, ← hr, ← sand_mul, ← sand_mul, ← sand_mul, ← sand_mul]
  exact congrArg _ ((passes_iff R).mp h)


def flatten (t : Marginal.Tensor K X Y) : Matrix (X × Y) K ℂ :=
  Matrix.of (fun p k => t k p.1 p.2)

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
theorem choi_flatten (t : Marginal.Tensor K X Y) :
    choi (ofTensor t) = flatten t * (flatten t)ᴴ := by
  ext ⟨x,y⟩ ⟨i,j⟩
  rfl

variable [DecidableEq K]

def move (W : Rot K) (U : Rot X) (V : Rot Y) (t : Marginal.Tensor K X Y) :
    Marginal.Tensor K X Y := fun k x y =>
  ∑ l, ∑ i, ∑ j, t l i j * (W k l * (U x i * V y j))

theorem flatten_move (W : Rot K) (U : Rot X) (V : Rot Y) (t : Marginal.Tensor K X Y) :
    flatten (move W U V t) = (pairRot U V).val * flatten t * W.valᵀ := by
  ext ⟨x,y⟩ k
  simp only [flatten,Matrix.of_apply, move, pairRot, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem transpose_right (W : Rot K) : W.valᵀ * (W.valᵀ)ᴴ = 1 := by
  ext i j
  exact orthogonal_col W i j

theorem choi_move (W : Rot K) (U : Rot X) (V : Rot Y) (t : Marginal.Tensor K X Y) :
    choi (ofTensor (move W U V t)) = sand (pairRot U V).val (choi (ofTensor t)) := by
  rw [choi_flatten, flatten_move, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ W.valᵀ,
    transpose_right, Matrix.mul_one, conjTranspose_mul, choi_flatten, sand]
  simp only [Matrix.mul_assoc]

theorem pass_move {t : Marginal.Tensor K X Y} (h : Marginal.Pass t)
    (W : Rot K) (U : Rot X) (V : Rot Y) : Marginal.Pass (move W U V t) := by
  rw [← passes_choi_iff,choi_move]
  exact passes_sand ((passes_choi_iff _).mpr h) U V

end Holant.Channel
