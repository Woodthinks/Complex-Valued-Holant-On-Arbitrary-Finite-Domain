import Holant.ManyOverlap
import Holant.ManyPhase

/-! Uniform control of phase to first order at every stabilizer. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Filter Topology
open Gauge (phase_near phaseRot Rot sin_control cis)

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem phases_overlap (r : Weights C D) (T : Op C D) :
    overlap T T (phases r) =
      ∑ x, ∑ y, (Complex.normSq (T x y) : ℂ) * cis (exponent r x y) := by
  simp only [overlap,pair,phases_act,← mul_assoc]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_comm (star _), Complex.star_def,Complex.mul_conj]

theorem phases_gap (r : Weights C D) (T : Op C D) :
    gap T (phases r) =
      ∑ x, ∑ y, (1 - Real.cos (exponent r x y)) * Complex.normSq (T x y) := by
  simp only [gap,phases_overlap, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,cis,Complex.exp_ofReal_mul_I_re,
    sub_mul,one_mul,Finset.sum_sub_distrib,normSq]
  simp only [mul_comm]

theorem phases_control {T : Op C D} (hb : Balanced T) (r : Weights C D) (ε : ℝ)
    (hk : ∀ x y, |exponent r x y| ≤ ε ∧ |exponent r x y| < Real.pi / 2) :
    |(overlap T T (phases r)).im| ≤ ε * gap T (phases r) := by
  have he : (overlap T T (phases r)).im =
      ∑ x, ∑ y, (Real.sin (exponent r x y) - exponent r x y) * Complex.normSq (T x y) := by
    simp only [phases_overlap,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,cis,Complex.exp_ofReal_mul_I_im,
      sub_mul,Finset.sum_sub_distrib,mean_zero hb,sub_zero]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he,phases_gap,Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun y _ => ?_
  rw [abs_mul,abs_of_nonneg (Complex.normSq_nonneg _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sin_control (hk x y).1 (hk x y).2) (Complex.normSq_nonneg _)

theorem relative_overlap (T : Op C D) (u v : Compact C D) :
    overlap (turn v⁻¹ T) (turn v⁻¹ T) (v⁻¹ * u * v) = overlap T T u := by
  unfold overlap
  rw [← turn_mul,mul_inv_cancel_right,turn_mul,pair_turn]

theorem local_control {T : Op C D} (hb : Balanced T) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ u : Compact C D in 𝓝 1, |(overlap T T u).im| ≤ ε * gap T u := by
  let b := min ε (Real.pi/2)
  let a := b / (2 * (Fintype.card C : ℝ) + 1)
  have ha : 0 < a := by unfold a b; have h := Real.pi_pos; positivity
  have h : ∀ᶠ u : Compact C D in 𝓝 1, ∀ i, ∃ (W : Rot D) (s : D → ℝ),
      (∀ j, |s j| < a) ∧ W⁻¹ * u i * W = phaseRot s := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).tendsto (1 : Compact C D)).eventually (phase_near ha)
  filter_upwards [h] with u hu
  choose v r hr heq using hu
  have h₁ (x y : C → D) : |exponent r x y| ≤ ε ∧ |exponent r x y| < Real.pi / 2 := by
    have h₃ : |exponent r x y| < b := by
      simp only [exponent,freq,← Finset.sum_sub_distrib]
      apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
      apply lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ => a+a)
        fun i _ => (abs_sub ..).trans (add_le_add (hr i _).le (hr i _).le))
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have h₄ : a * (2 * (Fintype.card C : ℝ) + 1) = b := div_mul_cancel₀ _ (by positivity)
      linarith
    exact ⟨(lt_min_iff.mp h₃).1.le,(lt_min_iff.mp h₃).2⟩
  have h₂ : v⁻¹ * u * v = phases r := funext heq
  have e := phases_control (turn_balanced hb v⁻¹) r ε h₁
  rw [← h₂, gap, relative_overlap, norm_turn] at e
  exact e

end Holant.Many
