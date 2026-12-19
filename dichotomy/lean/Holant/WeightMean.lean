import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Weighted conditional means on finite sets. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X J D : Type} [Fintype X]

def marginal (ℓ : X → D) (p : X → ℝ) (d : D) :=
  ∑ x, if ℓ x = d then p x else 0

def size (p u : X → ℝ) := ∑ x, p x * |u x|

variable (ℓ : X → D) (p : X → ℝ)

def cond (w : X → ℝ) (d : D) : ℝ :=
  marginal ℓ (fun x => p x * w x) d / marginal ℓ p d

def mean : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun w x := cond ℓ p w (ℓ x)
  map_add' u v := by
    ext x
    simp only [cond,marginal,Pi.add_apply,mul_add,← add_div,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' r u := by
    ext x
    simp only [cond,marginal,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    split <;> ring

theorem size_nonneg (hp : ∀ x, 0 ≤ p x) (w : X → ℝ) : 0 ≤ size p w :=
  sum_nonneg fun i _ => mul_nonneg (hp i) (abs_nonneg _)

theorem size_sub (hp : ∀ x, 0 ≤ p x) (u v : X → ℝ) :
    size p (u-v) ≤ size p u + size p v := by
  unfold size
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hp i)

theorem marginal_nonneg (hp : ∀ x, 0 ≤ p x) (a : D) : 0 ≤ marginal ℓ p a :=
  sum_nonneg fun x _ => by split; exact hp x; exact le_rfl

theorem point_le (hp : ∀ x, 0 ≤ p x) (x : X) : p x ≤ marginal ℓ p (ℓ x) :=
  (by simp : p x ≤ if ℓ x = ℓ x then p x else 0).trans
    (single_le_sum (f := fun y => if ℓ y = ℓ x then p y else 0)
      (fun y _ => by split; exact hp y; exact le_rfl) (mem_univ x))

theorem mean_fix (hp : ∀ x, 0 < p x) (u : D → ℝ) :
    mean ℓ p (u ∘ ℓ) = u ∘ ℓ := by
  ext x
  have ha := (hp x).trans_le (point_le ℓ p (fun i => (hp i).le) x)
  apply (div_eq_iff ha.ne').mpr
  unfold marginal
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [Function.comp_apply]
  split <;> simp_all [mul_comm]

theorem push [Fintype D] (u : D → ℝ) :
    ∑ x, p x * u (ℓ x) = ∑ a, marginal ℓ p a * u a := by
  simp only [marginal,sum_mul]
  rw [sum_comm (s := (univ : Finset D))]
  simp

theorem total [Fintype D] : ∑ a, marginal ℓ p a = ∑ x, p x := by
  simpa only [mul_one] using (push ℓ p (fun _ => 1)).symm

theorem cond_bound (hp : ∀ x, 0 ≤ p x) (w : X → ℝ) (a : D) :
    marginal ℓ p a * |cond ℓ p w a| ≤ marginal ℓ (fun x => p x * |w x|) a := by
  have hn := marginal_nonneg ℓ p hp a
  by_cases h : marginal ℓ p a = 0
  · rw [h,zero_mul]
    exact marginal_nonneg _ _ (fun x => mul_nonneg (hp x) (abs_nonneg _)) _
  rw [cond,abs_div,abs_of_nonneg hn,mul_div_cancel₀ _ h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i _
  split <;> simp [abs_mul,abs_of_nonneg (hp i)]

theorem mean_bound [Fintype D] (hp : ∀ x, 0 ≤ p x) (w : X → ℝ) :
    size p (mean ℓ p w) ≤ size p w := by
  have e := push ℓ p (fun a => |cond ℓ p w a|)
  exact e.le.trans ((sum_le_sum (fun a _ => cond_bound ℓ p hp w a)).trans
    (total ℓ (fun x => p x * |w x|)).le)

theorem mean_point (hp : ∀ x, 0 ≤ p x) (w : X → ℝ) (x : X) :
    marginal ℓ p (ℓ x) * |mean ℓ p w x| ≤ size p w := by
  refine (cond_bound ℓ p hp w (ℓ x)).trans (sum_le_sum fun y _ => ?_)
  split
  · exact le_rfl
  exact mul_nonneg (hp y) (abs_nonneg _)

end Holant.Weight
