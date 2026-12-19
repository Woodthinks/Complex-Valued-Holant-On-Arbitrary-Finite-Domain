import Holant.TorusDiagonal

/-! Characters of log weights give admissible unitary filters which
commute with every diagonal marginal. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Gauge Corners Mixing Interpolation Finset
open scoped MatrixOrder ComplexOrder Classical
variable {X : Type} [Fintype X] [DecidableEq X] {S : Set (Op X)}
    {U : Rot X} {p : X → ℝ}

def angleUnit (a : ℝ) := Complex.exp ((a : ℂ) * Complex.I)

theorem angleUnit_star (a : ℝ) : star (angleUnit a) * angleUnit a = 1 := by
  rw [angleUnit,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_I,
    Complex.conj_ofReal,mul_neg,← Complex.exp_add,neg_add_cancel,Complex.exp_zero]

def angleGate (U : Rot X) (p : X → ℝ) := rotateDiagonal U (angleUnit ∘ p)

theorem angleGate_left (U : Rot X) (p : X → ℝ) : (angleGate U p)ᴴ * angleGate U p = 1 := by
  rw [angleGate,rotateDiagonal_star,rotateDiagonal_mul,← rotateDiagonal_one U]
  congr 1
  exact funext fun _ => angleUnit_star _

theorem angleGate_density (U : Rot X) (p z : X → ℝ) :
    angleGate U p * realRotate U z * (angleGate U p)ᴴ = realRotate U z := by
  rw [angleGate,realRotate,rotateDiagonal_star,rotateDiagonal_mul,rotateDiagonal_mul]
  congr 1
  funext x
  simp only [Pi.mul_apply,Pi.star_apply,Function.comp_apply]
  rw [mul_comm _ (star _),← mul_assoc,angleUnit_star,one_mul]

theorem angleGate_allowed (h1 : (1 : Op X) ∈ S)
    (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) (hp : p ∈ toral S U) :
    tab (angleGate U p) ∈ cone (tab '' S) := by
  have ht : realRotate U p ∈ tangent S := hp
  apply diagonal_from_tangent h1 hm ht
  intro n x y he
  simp only [Function.comp_apply,angleUnit,← Complex.exp_sum,← Finset.sum_mul,he]

end Holant.Channel
