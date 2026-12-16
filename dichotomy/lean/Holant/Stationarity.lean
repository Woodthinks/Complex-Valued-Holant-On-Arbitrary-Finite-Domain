import Holant.Minimum
import Holant.Variation
import Holant.Tangent
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-! First variations along a single elementary matrix. At a minimum,
varying its real and imaginary parts simultaneously in a direction chosen
from the discrepancy gives the squared modulus of that discrepancy. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Gauge
open Holant.Directed Filter Topology

variable {D : Type} [Fintype D] [DecidableEq D]

def discrepancy (U : Four D) (a : Bool) (i j : D) : ℂ :=
  (∑ k, ∑ u, ∑ v, loop U a i k u v * star (loop U a j k u v)) -
    (∑ k, ∑ u, ∑ v, loop U a k j u v * star (loop U a k i u v))

def firstOrder (U : Four D) (a : Bool) (i j b c u v : D) : ℂ :=
  ((if b = j then loop U a i c u v else 0) -
    (if c = i then loop U a b j u v else 0)) * star (loop U a b c u v)

theorem firstOrder_sum (U : Four D) (a : Bool) (i j : D) :
    (∑ b, ∑ c, ∑ u, ∑ v, firstOrder U a i j b c u v) = discrepancy U a i j := by
  simp only [firstOrder, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq', discrepancy]

theorem real_direction (U : Four D) (a : Bool) (i j : D) (z : ℂ) :
    (∑ b, ∑ c, ∑ u, ∑ v, 2 * (z * firstOrder U a i j b c u v).re) =
      2 * (z * discrepancy U a i j).re := by
  rw [← firstOrder_sum]
  simp only [Finset.mul_sum, Complex.re_sum]

private theorem vanishes (z : ℂ) (h : ∀ x : ℂ, 2 * (x * z).re = 0) : z = 0 := by
  have r := h (star z)
  rw [mul_comm (star z), Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at r
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp r).resolve_left two_ne_zero)

def along (U : Four D) (a : Bool) (i j : D) (z : ℂ) (t : ℝ) :=
  vary U a j i ((t : ℂ) * z) (correction (decide (j = i)) z t)

theorem along_entry (U : Four D) (a : Bool) (i j : D) (z : ℂ) (b c u v : D) :
    HasDerivAt (fun t : ℝ => Complex.normSq (loop (along U a i j z t) a b c u v))
      (2 * (z * firstOrder U a i j b c u v).re) 0 := by
  have h := tangent (decide (j = i)) z (loop U a b c u v)
    (if b = j then loop U a i c u v else 0)
    (if c = i then loop U a b j u v else 0)
    (if b = j ∧ c = i then loop U a i j u v else 0)
  simpa only [along, loop_vary, firstOrder, mul_ite, mul_zero] using h

theorem along_energy (U : Four D) (a : Bool) (i j : D) (z : ℂ) :
    HasDerivAt (fun t : ℝ => energy (along U a i j z t))
      (2 * (z * discrepancy U a i j).re) 0 := by
  rw [← real_direction]
  simp_rw [energy_loop _ a]
  refine HasDerivAt.fun_sum fun b _ => ?_
  refine HasDerivAt.fun_sum fun c _ => ?_
  refine HasDerivAt.fun_sum fun u _ => ?_
  refine HasDerivAt.fun_sum fun v _ => ?_
  exact along_entry U a i j z b c u v

theorem energy_at_zero (U : Four D) (a : Bool) (i j : D) (z : ℂ) :
    energy (along U a i j z 0) = energy U := by
  rw [energy_loop _ a, energy_loop U a]
  simp [along,loop_vary]

theorem minimum_balanced {T U : Four D} (hu : U ∈ closure (orbit T))
    (hmin : ∀ V ∈ closure (orbit T), energy U ≤ energy V) : Balanced U := by
  intro a i j
  apply sub_eq_zero.mp
  change discrepancy U a i j = 0
  apply vanishes
  intro z
  have hm : IsLocalMin (fun t : ℝ => energy (along U a i j z t)) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, energy (along U a i j z 0) ≤ energy (along U a i j z t)
    rw [energy_at_zero]
    filter_upwards [correction_law (decide (j = i)) z] with t ht
    apply hmin
    apply vary_mem hu
    simpa only [decide_eq_true_eq] using ht
  exact hm.hasDerivAt_eq_zero (along_energy U a i j z)

theorem balanced_exists (T : Four D) : ∃ U ∈ closure (orbit T), Balanced U ∧
    (∀ V ∈ closure (orbit T), energy U ≤ energy V) ∧ (∀ c : Cover, c.value U = c.value T) := by
  obtain ⟨U,hu,hmin⟩ := minimum_exists T
  exact ⟨U,hu,minimum_balanced hu hmin,hmin,closure_invariant hu⟩

/-- On passing alphabets one obtains an actual ordinary representative,
or every nonempty cover vanishes. -/
theorem alternatives {F : Alphabet D} (h : Passes F) (G : Gadget F) :
    (∀ c : Cover, 0 < c.n → partition (G.expand c) = 0) ∨
    ∃ U : Four D, U ∈ closure (orbit G.eval) ∧ Balanced U ∧ U ≠ 0 ∧ Ordinary U ∧
      ∀ c : Cover, partition (G.expand c) = c.value U := by
  obtain ⟨U,hu,hb,_,_⟩ := balanced_exists G.eval
  by_cases he : U = 0
  · exact .inl (vanishing G (he ▸ hu))
  · exact .inr ⟨U,hu,hb,he,h G U hu hb he,cover_eval G hu⟩

end Holant.Gauge
