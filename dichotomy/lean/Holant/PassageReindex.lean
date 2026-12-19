import Holant.PassageNormalize
import Holant.TorusDiagonal

/-! Column changes between a chosen common wire and an incidence. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Passage
open Matrix Gauge Mixing
open scoped MatrixOrder ComplexOrder Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (Q : Rot Y) (e : X ≃ Y)

def columns := Q.val.submatrix id e

omit [Fintype X] in
theorem columns_left : (columns Q e)ᴴ * columns Q e = 1 := by
  ext i j
  change (Q.valᴴ * Q.val) (e i) (e j) = (1 : Op X) i j
  rw [rot_left]
  simp [Matrix.one_apply]

omit [DecidableEq X] in
theorem columns_right : columns Q e * (columns Q e)ᴴ = 1 := by
  ext i j
  nth_rw 1 [← unitary_right Q,Matrix.mul_apply,Matrix.mul_apply,← e.sum_comp]
  rfl

omit [DecidableEq X] [Fintype X] in
theorem columns_mul (U : Matrix Z Y ℂ) (x : Z) (i : X) :
    (U * columns Q e) x i = (U * Q.val) x (e i) := rfl

theorem columns_expand (p : X → ℝ) (q : Y → ℝ) (h : ∀ i, q (e i) = p i) :
    expand (columns Q e) (diagonal fun i => (p i : ℂ)) = realRotate Q q := by
  change columns Q e * _ * (columns Q e)ᴴ =
    Q.val * diagonal (fun i => (q i : ℂ)) * Q.valᴴ
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply,← e.sum_comp]
  simp only [columns,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq,
    Matrix.mul_diagonal,h]

end Holant.Channel.Passage
