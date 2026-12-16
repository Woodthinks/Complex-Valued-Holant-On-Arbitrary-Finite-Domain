import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Recovering rational kernels from moments on a compact space.
A recurrence replaces any interchange between an infinite series and an
integral. The pair of moments allows comparison of two different orbits. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Moments

open MeasureTheory Filter Topology
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ]

theorem integ {E : Type} [NormedAddCommGroup E] {f : G → E} (h : Continuous f) :
    Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

def moment (μ : Measure G) (x f : G → ℂ) (n : ℕ) :=
  ∫ g, x g ^ n * f g ∂μ

omit [OpensMeasurableSpace G] in
theorem moment_bound {x f : G → ℂ} {E : ℝ} (h : ∀ g, ‖x g‖ ≤ E) (hc : Continuous f) :
    ∃ B : ℝ, ∀ n, ‖moment μ x f n‖ ≤ E^n * B := by
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨b * μ.real Set.univ,fun n => ?_⟩
  rw [← mul_assoc]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with g
  rw [norm_mul,norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h g) n) (hb g (Set.mem_univ _))
    (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans (h g)) _)

theorem recurrence_zero {E c B : ℝ} (hE : 0 ≤ E) (hc : E < c) (m : ℕ → ℂ)
    (he : ∀ n, m (n+1) = (c : ℂ) * m n) (hb : ∀ n, ‖m n‖ ≤ E^n * B) :
    ∀ n, m n = 0 := by
  have e (n : ℕ) : m n = (c : ℂ) ^ n * m 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [he,ih,pow_succ',mul_assoc]
  have cp : 0 < c := hE.trans_lt hc
  have r := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hE cp.le)
    ((div_lt_one cp).mpr hc)
  have z : ‖m 0‖ ≤ 0 := by
    have ht : Tendsto (fun n : ℕ => (E / c)^n * B) atTop (𝓝 0) := by
      simpa only [zero_mul] using r.mul_const B
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun n => ?_
    have k := hb n
    rw [e n,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp] at k
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos cp n),mul_comm]
    exact k
  intro n
  rw [e n,norm_eq_zero.mp (le_antisymm z (norm_nonneg _)),mul_zero]

variable {x y f k : G → ℂ} {c E : ℝ}

def pole (c : ℝ) (x f : G → ℂ) (m : ℕ) (g : G) : ℂ :=
  f g / ((c : ℂ) - x g)^m

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
theorem away (hx : ∀ g, ‖x g‖ ≤ E) (hc : E < c) (g : G) : (c : ℂ) - x g ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have h₁ := (Complex.re_le_norm (x g)).trans (hx g)
  rw [← h,Complex.ofReal_re] at h₁
  exact hc.not_ge h₁

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
theorem pole_continuous (ax : Continuous x) (af : Continuous f)
    (hx : ∀ g, ‖x g‖ ≤ E) (hc : E < c) (m : ℕ) : Continuous (pole c x f m) :=
  af.div ((continuous_const.sub ax).pow m) (fun g => pow_ne_zero _ (away hx hc g))

theorem moment_step (ax : Continuous x) (af : Continuous f)
    (hx : ∀ g, ‖x g‖ ≤ E) (hc : E < c) (m n : ℕ) :
    moment μ x (pole c x f m) n =
      (c : ℂ) * moment μ x (pole c x f (m+1)) n - moment μ x (pole c x f (m+1)) (n+1) := by
  have hf := pole_continuous ax af hx hc (m+1)
  unfold moment
  rw [← integral_const_mul, ← integral_sub
    (integ (show Continuous (fun g => (c : ℂ) * (x g ^ n * pole c x f (m+1) g))
      from continuous_const.mul ((ax.pow n).mul hf)))
    (integ (show Continuous (fun g => x g ^ (n+1) * pole c x f (m+1) g)
      from (ax.pow (n+1)).mul hf))]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have h := away hx hc g
  simp only [pole, pow_succ]
  field_simp

theorem pole_eq (ax : Continuous x) (ay : Continuous y) (af : Continuous f) (ak : Continuous k)
    (hx : ∀ g, ‖x g‖ ≤ E) (hy : ∀ g, ‖y g‖ ≤ E) (hE : 0 ≤ E) (hc : E < c)
    (he : ∀ n, moment μ x f n = moment μ y k n) (m : ℕ) :
    ∀ n, moment μ x (pole c x f m) n = moment μ y (pole c y k m) n := by
  induction m with
  | zero =>
    have a (x f : G → ℂ) : pole c x f 0 = f := funext fun _ => by simp [pole]
    rwa [a,a]
  | succ m ih =>
    obtain ⟨B,hB⟩ := moment_bound (μ := μ) hx (pole_continuous ax af hx hc (m+1))
    obtain ⟨C,hC⟩ := moment_bound (μ := μ) hy (pole_continuous ay ak hy hc (m+1))
    intro n
    apply sub_eq_zero.mp
    apply recurrence_zero (B := B+C) hE hc
      (fun i => moment μ x (pole c x f (m+1)) i - moment μ y (pole c y k (m+1)) i) _ _ n
    · intro i
      have e := ih i
      rw [moment_step ax af hx hc, moment_step ay ak hy hc] at e
      rw [mul_sub]
      linear_combination -e
    · intro i
      rw [mul_add]
      exact (norm_sub_le _ _).trans (add_le_add (hB i) (hC i))

theorem resolvent_eq (ax : Continuous x) (ay : Continuous y) (af : Continuous f) (ak : Continuous k)
    (hx : ∀ g, ‖x g‖ ≤ E) (hy : ∀ g, ‖y g‖ ≤ E) (hE : 0 ≤ E) (hc : E < c)
    (he : ∀ n, moment μ x f n = moment μ y k n) (m : ℕ) :
    ∫ g, (pole c x f m g - pole c y k m g) ∂μ = 0 := by
  rw [integral_sub (integ (pole_continuous ax af hx hc m))
    (integ (pole_continuous ay ak hy hc m)),sub_eq_zero]
  simpa only [moment,pow_zero,one_mul] using pole_eq ax ay af ak hx hy hE hc he m 0

end Holant.Moments
