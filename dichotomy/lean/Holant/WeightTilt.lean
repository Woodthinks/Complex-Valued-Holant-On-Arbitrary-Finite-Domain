import Holant.WeightMean

/-! Exponential tilts and their limits on the zero face. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X J D : Type} [Fintype X]

open Filter Topology

def tilt (p u : X → ℝ) (x : X) := p x * Real.exp (u x)

def keep (p s : X → ℝ) (x : X) := if s x = 0 then p x else 0

def cool (p s : X → ℝ) (n : ℕ) := tilt p (-(n : ℝ) • s)

omit [Fintype X] in
theorem tilt_pos {p : X → ℝ} (hp : ∀ x, 0 < p x) (u : X → ℝ) (x : X) :
    0 < tilt p u x := mul_pos (hp _) (Real.exp_pos _)

omit [Fintype X] in
theorem tilt_sum (p u v : X → ℝ) : tilt p (u + v) = tilt (tilt p u) v := by
  ext x
  simp only [tilt,Pi.add_apply,Real.exp_add,mul_assoc]

omit [Fintype X] in
theorem cool_entry (p s : X → ℝ) (x : X) (n : ℕ) :
    cool p s n x = p x * Real.exp (-s x) ^ n := by
  dsimp only [cool,tilt,Pi.smul_apply,smul_eq_mul]
  rw [← Real.exp_nat_mul,neg_mul,mul_neg]

omit [Fintype X] in
theorem kept (p s : X → ℝ) (n : ℕ) (x : X) (hx : s x = 0) :
    cool p s n x = p x := by simp [cool_entry,hx]

variable {s : X → ℝ} (p : X → ℝ) (hs : ∀ x, 0 ≤ s x)
include hs

omit [Fintype X] in
theorem cool_limit (x : X) : Tendsto (fun n => cool p s n x) atTop (𝓝 (keep p s x)) := by
  by_cases h : s x = 0
  · simp [kept p s _ x h,keep,h]
  have e : Real.exp (-s x) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ((hs x).lt_of_ne' h))
  simpa only [cool_entry,keep,h,ite_false,mul_zero] using
    (tendsto_const_nhds (x := p x)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le e)

theorem cool_size : Tendsto (fun n => size (cool p s n) s) atTop (𝓝 0) := by
  have hv := tendsto_finsetSum (univ : Finset X) (fun i _ =>
    (cool_limit p hs i).mul (tendsto_const_nhds (x := |s i|)))
  have he : ∑ i, keep p s i * |s i| = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases h : s i = 0 <;> simp [keep,h]
  rw [he] at hv
  exact hv

theorem cool_marginal (ℓ : X → D) (d : D) :
    Tendsto (fun n => marginal ℓ (cool p s n) d) atTop (𝓝 (marginal ℓ (keep p s) d)) := by
  apply tendsto_finsetSum
  intro i _
  by_cases h : ℓ i = d
  · simpa only [h,ite_true] using cool_limit p hs i
  simp only [h,ite_false]
  exact tendsto_const_nhds

end Holant.Weight
