import Holant.EmpiricalPhase

/-! Extending a phase rotation by the identity on inactive coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Channel.Saturation
open Matrix Finset Gauge Mixing
open scoped Classical

theorem star_angle (a : ℝ) : star (angleUnit a) = angleUnit (-a) := by
  rw [angleUnit,angleUnit,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_I,
    Complex.conj_ofReal,mul_neg,Complex.ofReal_neg,neg_mul]

theorem angle_add (a b : ℝ) : angleUnit (a + b) = angleUnit a * angleUnit b := by
  rw [angleUnit,angleUnit,angleUnit,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem angle_sum {I : Type} (s : Finset I) (a : I → ℝ) :
    angleUnit (∑ i ∈ s,a i) = ∏ i ∈ s,angleUnit (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [angleUnit]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,angle_add,ih]

variable {D X Y : Type} [Fintype D] [DecidableEq D]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (U : Matrix D X ℂ) (V : Matrix D Y ℂ) (a : X → ℝ) (b : Y → ℝ)

def rotate := (1 : Op D) + U * diagonal (fun x => angleUnit (a x) - 1) * Uᴴ

omit [Fintype D] in
theorem rotate_entry (i j : D) :
    rotate U a i j = (if i = j then 1 else 0) +
      ∑ x,U i x * (angleUnit (a x) - 1) * star (U j x) := by
  rw [rotate,Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]

omit [Fintype D] in
theorem rotate_mirror (e : X ≃ Y) (hu : ∀ i x,V i (e x) = star (U i x))
    (ha : ∀ x,b (e x) = -a x) : rotate V b = (rotate U a)ᴴᵀ := by
  ext i j
  rw [Matrix.transpose_apply,Matrix.conjTranspose_apply,rotate_entry,rotate_entry,
    ← e.sum_comp,star_add,star_sum]
  refine congrArg₂ (· + ·) (by split <;> simp) (sum_congr rfl fun x _ => ?_)
  rw [hu,hu,ha,star_star,star_mul,star_mul,star_sub,star_one,star_angle,star_star]
  ac_rfl

omit [Fintype D] in
theorem rotate_zero : rotate U 0 = 1 := by
  have he : (fun x : X => angleUnit ((0 : X → ℝ) x) - 1) = 0 := by
    funext x; simp [angleUnit]
  rw [rotate,he,Matrix.diagonal_zero',Matrix.mul_zero,Matrix.zero_mul,add_zero]

omit [Fintype D] in
theorem rotate_adj : (rotate U a)ᴴ = rotate U (-a) := by
  rw [rotate,rotate,Matrix.conjTranspose_add,Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul,Matrix.diagonal_conjTranspose,← Matrix.mul_assoc]
  simp only [Pi.star_def,Pi.neg_apply,star_sub,star_one,star_angle]

theorem rotate_columns (hu : Uᴴ * U = 1) :
    rotate U a * U = U * diagonal (angleUnit ∘ a) := by
  have he : diagonal (fun x => angleUnit (a x) - 1) = diagonal (angleUnit ∘ a) - 1 := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [rotate,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one,
    he,Matrix.mul_sub,Matrix.mul_one,add_sub_cancel]

theorem rotate_iso (hu : Uᴴ * U = 1) : (rotate U a)ᴴ * rotate U a = 1 := by
  have h : (rotate U a)ᴴ * U = U * diagonal (angleUnit ∘ (-a)) := by
    rw [rotate_adj,rotate_columns U (-a) hu]
  have e : diagonal (fun x => angleUnit ((-a) x) - 1) +
      diagonal (angleUnit ∘ (-a)) * diagonal (fun x => angleUnit (a x) - 1) = 0 := by
    rw [diagonal_mul_diagonal,diagonal_add]
    have hh : (fun x => angleUnit ((-a) x) - 1 +
        (angleUnit ∘ (-a)) x * (angleUnit (a x) - 1)) = 0 := by
      funext x
      simp only [Pi.neg_apply,Function.comp_apply,← star_angle,mul_sub,
        angleUnit_star,mul_one,Pi.zero_apply]
      ring
    rw [hh,diagonal_zero']
  calc
    _ = (rotate U a)ᴴ * (1 + U * diagonal (fun x => angleUnit (a x) - 1) * Uᴴ) := rfl
    _ = 1 := by
      rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,h,
        rotate_adj,rotate,add_assoc,← Matrix.add_mul,Matrix.mul_assoc U (diagonal _) (diagonal _),
        ← Matrix.mul_add,e,Matrix.mul_zero,Matrix.zero_mul,add_zero]

end Holant.Channel.Saturation
