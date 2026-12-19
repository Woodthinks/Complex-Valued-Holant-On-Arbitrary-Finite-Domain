import Holant.ChannelFlagLayer
import Mathlib.Algebra.Polynomial.Roots

/-!
# Characters of the diagonal subgroup on truncated powers

The signed multiplicity of a physical state is an integer. Characters
separate these integers over every infinite field, including algebraic
closures of finite fields. Real weights are linear combinations of the
signed multiplicities.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

open Physical (Group)

namespace Powers


variable {n : ℕ}

def score (w : C → D → ℝ) (a : Term C D n) : ℝ := ∑ i, weight w (a.2 i)

def count (c : C) (d : D) (x : Word C D) : ℤ :=
  (if x (c,false) = d then 1 else 0) - (if x (c,true) = d then 1 else 0)

def tally (c : C) (d : D) (a : Term C D n) : ℤ := ∑ i, count c d (a.2 i)

omit [DecidableEq C] in
theorem weight_count (w : C → D → ℝ) (x : Word C D) :
    weight w x = ∑ c, ∑ d, (count c d x : ℝ) * w c d := by
  rw [weight,Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  simp only [count,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_one,sub_mul,sum_sub_distrib,ite_mul]
  simp [signed,sub_eq_add_neg,add_comm]

omit [DecidableEq C] in
theorem score_tally (w : C → D → ℝ) (a : Term C D n) :
    score w a = ∑ c, ∑ d, (tally c d a : ℝ) * w c d := by
  simp only [score,weight_count,tally,Int.cast_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem different_powers [Infinite K] {m n : ℤ} (h : ∀ z : Kˣ, z ^ m = z ^ n) : m = n := by
  let q := m.natAbs + n.natAbs
  let a := (m+q).toNat
  let b := (n+q).toNat
  have he : (a : ℤ) = m + q := Int.toNat_of_nonneg (by unfold q; omega)
  have hf : (b : ℤ) = n + q := Int.toNat_of_nonneg (by unfold q; omega)
  have h₁ (z : Kˣ) : z^a = z^b := by
    rw [← zpow_natCast,← zpow_natCast,he,hf,zpow_add,zpow_add,h]
  have h₂ : (Polynomial.X : Polynomial K)^(a+1) = Polynomial.X^(b+1) := by
    apply Polynomial.funext
    intro x
    by_cases hx : x = 0
    · simp [hx]
    simp only [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_mul,pow_succ]
    exact congrArg (· * x) (show x^a = x^b from by
      simpa using congrArg (fun z : Kˣ => (z : K)) (h₁ (Units.mk0 x hx)))
  have h₃ := congrArg Polynomial.natDegree h₂
  simp only [Polynomial.natDegree_X_pow] at h₃
  omega

def scale (c : C) (d : D) (z : Kˣ) : Group K C D := fun e =>
  ⟨Matrix.diagonal (fun i => if e = c ∧ i = d then (z : K) else 1),
   Matrix.diagonal (fun i => if e = c ∧ i = d then ((z⁻¹ : Kˣ) : K) else 1),
   by
     rw [Matrix.diagonal_mul_diagonal]
     ext i j
     by_cases h : i=j
     · subst j
       simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
       split <;> simp
     · simp [h],
   by
     rw [Matrix.diagonal_mul_diagonal]
     ext i j
     by_cases h : i=j
     · subst j
       simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
       split <;> simp
     · simp [h]⟩

theorem diag_kernel (c : C) (d : D) (z : Kˣ) (x : Word C D) :
    kernel (scale c d z) x x = ((z^(count c d x) : Kˣ) : K) := by
  rw [kernel,Fintype.prod_prod_type,prod_eq_single_of_mem c (mem_univ _)]
  · by_cases h : x (c,false) = d <;> by_cases e : x (c,true) = d <;>
      simp [Fiber.entry,count,scale,h,e]
  · intro y _ hy
    simp [Fiber.entry,scale,hy]

theorem off_kernel (c : C) (d : D) (z : Kˣ) {x y : Word C D} (h : x ≠ y) :
    kernel (scale c d z) x y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply prod_eq_zero (mem_univ i)
  simp [Fiber.entry,scale,hi,hi.symm]

theorem val_sum (z : Kˣ) {I : Type} (s : Finset I) (m : I → ℤ) :
    ((z ^ (∑ i ∈ s, m i) : Kˣ) : K) = ∏ i ∈ s, ((z ^ m i : Kˣ) : K) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,zpow_add,Units.val_mul,ih]

theorem move_scale (c : C) (d : D) (z : Kˣ) (u : Layer K C D n) (a : Term C D n) :
    move n (scale c d z) u a = ((z^(tally c d a) : Kˣ) : K) * u a := by
  simp only [move,LinearMap.coe_mk,AddHom.coe_mk]
  rw [sum_eq_single_of_mem a.2 (mem_univ _)]
  · simp only [diag_kernel,tally,val_sum]
  · intro y _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (off_kernel c d z hi.symm)) _


end Powers

end Packed

end Holant.Channel.Filtration