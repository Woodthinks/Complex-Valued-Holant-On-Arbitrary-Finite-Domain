import Holant.SpecializationReal
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Basic

/-! A common family of algebraic substitutions respecting conjugation.
The filter is shared by every fixed collection of tensor expressions. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Filter
open scoped Topology

def sub (k : Index) (z : ℂ) : ℂ := ⟨real k z.re,real k z.im⟩

def inc : ℝ →ₐ[ℚ] ℂ where
  toRingHom := algebraMap ℝ ℂ
  commutes' := by intro q; simp

theorem algebraic (k : Index) (z : ℂ) : IsAlgebraic ℚ (sub k z) := by
  have h (r : ℝ) : IsAlgebraic ℚ (real k r : ℂ) :=
    IsAlgebraic.algHom inc (algebraic_real k r)
  rw [← Complex.re_add_im (sub k z)]
  exact (h _).add ((h _).mul (Complex.isIntegral_I ℚ).isAlgebraic)

theorem tends (z : ℂ) : Tendsto (fun k => sub k z) along (𝓝 z) := by
  have e := ((tends_real z.re).ofReal.add ((tends_real z.im).ofReal.mul
    (tendsto_const_nhds (x := Complex.I))))
  rw [Complex.re_add_im] at e
  exact e.congr fun _ => Complex.re_add_im _

theorem sub_real (r : ℝ) : ∀ᶠ k in along, sub k r = (real k r : ℂ) := by
  filter_upwards [real_zero] with k h
  apply Complex.ext <;> simp [sub,h]

theorem sub_zero : ∀ᶠ k in along, sub k 0 = 0 := by
  filter_upwards [real_zero] with k h
  apply Complex.ext <;> simp [sub,h]

theorem sub_one : ∀ᶠ k in along, sub k 1 = 1 := by
  filter_upwards [real_zero,real_one] with k h g
  apply Complex.ext <;> simp [sub,h,g]

theorem sub_neg (z : ℂ) : ∀ᶠ k in along, sub k (-z) = -sub k z := by
  filter_upwards [real_neg z.re,real_neg z.im] with k h g
  apply Complex.ext <;> simp [sub,h,g]

theorem sub_star (z : ℂ) : ∀ᶠ k in along, sub k (star z) = star (sub k z) := by
  filter_upwards [real_neg z.im] with k h
  apply Complex.ext <;> simp [sub,h]

theorem sub_add (z w : ℂ) : ∀ᶠ k in along, sub k (z+w) = sub k z + sub k w := by
  filter_upwards [real_add z.re w.re,real_add z.im w.im] with k h g
  apply Complex.ext <;> simp [sub,h,g]

theorem sub_mul (z w : ℂ) : ∀ᶠ k in along, sub k (z*w) = sub k z * sub k w := by
  filter_upwards [real_sub (z.re*w.re) (z.im*w.im),real_add (z.re*w.im) (z.im*w.re),
    real_mul z.re w.re,real_mul z.im w.im,real_mul z.re w.im,real_mul z.im w.re]
    with k h₁ h₂ h₃ h₄ h₅ h₆
  apply Complex.ext <;> simp [sub,h₁,h₂,h₃,h₄,h₅,h₆]

theorem sub_pow (z : ℂ) (n : ℕ) : ∀ᶠ k in along, sub k (z^n) = sub k z ^ n := by
  induction n with
  | zero => simpa using sub_one
  | succ n ih =>
    filter_upwards [ih,sub_mul (z^n) z] with k h g
    rw [pow_succ,g,h,pow_succ]

variable {I : Type} [Fintype I]

theorem sub_sum (v : I → ℂ) : ∀ᶠ k in along, sub k (∑ i, v i) = ∑ i, sub k (v i) := by
  classical
  suffices h : ∀ s : Finset I, ∀ᶠ k in along, sub k (∑ i ∈ s, v i) = ∑ i ∈ s, sub k (v i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using sub_zero
  | @insert a s ha ih =>
    filter_upwards [ih,sub_add (v a) (∑ i ∈ s, v i)] with k h g
    rw [Finset.sum_insert ha,g,h,Finset.sum_insert ha]

theorem sub_prod (v : I → ℂ) : ∀ᶠ k in along, sub k (∏ i, v i) = ∏ i, sub k (v i) := by
  classical
  suffices h : ∀ s : Finset I, ∀ᶠ k in along, sub k (∏ i ∈ s, v i) = ∏ i ∈ s, sub k (v i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using sub_one
  | @insert a s ha ih =>
    filter_upwards [ih,sub_mul (v a) (∏ i ∈ s, v i)] with k h g
    rw [Finset.prod_insert ha,g,h,Finset.prod_insert ha]

end Holant.Specialization
