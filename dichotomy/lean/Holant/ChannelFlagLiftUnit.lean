import Holant.ChannelFlagTranslate
import Holant.ChannelFlagLocalAct

/-!
# Extending a unitary inside an occupied coordinate set

The complement is fixed pointwise. Thus every labeling preserved on
the active coordinates is also preserved by the extended map.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Channel.Filtration.Controlled
open Matrix Finset
open scoped Classical
variable {D K : Type} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
    (e : K ↪ D)

omit [Fintype D] [Fintype K] [DecidableEq K] in
theorem inc_star : (inc ℂ e)ᴴ = (inc ℂ e)ᵀ := by
  ext i j
  simp [inc]

omit [Fintype D] [DecidableEq K] in
theorem extend_diff (A B : Matrix K K ℂ) :
    extend e (A-B) = extend e A - extend e B := by
  rw [extend,Matrix.mul_sub,Matrix.sub_mul]
  rfl

def fixOutside (A : Matrix K K ℂ) : Matrix D D ℂ := 1 + extend e (A-1)

theorem fixOutside_inc (A : Matrix K K ℂ) :
    fixOutside e A * inc ℂ e = inc ℂ e * A := by
  rw [fixOutside,Matrix.add_mul,Matrix.one_mul,extend,Matrix.mul_assoc,inc_left,
    Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one,add_sub_cancel]

omit [Fintype D] in
theorem fixOutside_adj (A : Matrix K K ℂ) :
    (fixOutside e A)ᴴ = fixOutside e Aᴴ := by
  rw [fixOutside,fixOutside,extend,extend,Matrix.conjTranspose_add,
    Matrix.conjTranspose_one,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_sub,Matrix.conjTranspose_one,← inc_star,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem fixOutside_mul (A B : Matrix K K ℂ) :
    fixOutside e A * fixOutside e B = fixOutside e (A*B) := by
  simp only [fixOutside,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
    ← extend_mul,Matrix.sub_mul,Matrix.mul_sub,extend_diff]
  abel

omit [Fintype D] in
theorem fixOutside_one : fixOutside e 1 = 1 := by
  simp [fixOutside,extend]

omit [Fintype D] in
theorem fixOutside_stays (p : D → D) (A : Matrix K K ℂ)
    (ha : ∀ i j,A i j ≠ 0 → p (e i) = p (e j)) :
    Fiber.Stays p (fixOutside e A) := by
  intro i j hn
  by_contra h
  have hij : i ≠ j := fun t => h (congrArg p t)
  rw [fixOutside,Matrix.add_apply,Matrix.one_apply_ne hij,zero_add,extend,Matrix.mul_apply] at hn
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hj : j = e x := by
    by_contra he
    exact right_ne_zero_of_mul hx (by simp [inc,he])
  subst j
  have hz := left_ne_zero_of_mul hx
  rw [Matrix.mul_apply] at hz
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hi : i = e y := by
    by_contra he
    exact left_ne_zero_of_mul hy (by simp [inc,he])
  subst i
  have e' : y ≠ x := fun t => h (congrArg (p ∘ e) t)
  exact h (ha y x (by simpa [Matrix.one_apply,e'] using right_ne_zero_of_mul hy))

end Holant.Channel.Filtration.Controlled
