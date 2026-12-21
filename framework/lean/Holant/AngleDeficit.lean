import Holant.SmallAngle
import Holant.Overlap

/-! The imaginary part of the overlap is smaller than its real deficit
near the identity. This is where the paired moment equations enter. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Gauge
open Filter Topology _root_.Holant.Directed

private theorem sin_control_pos {x : ℝ} (hx : 0 ≤ x) (hp : x < Real.pi / 2) :
    |Real.sin x - x| ≤ |x| * (1 - Real.cos x) := by
  have he := Real.le_tan hx hp
  rw [Real.tan_eq_sin_div_cos] at he
  have hc := Real.cos_pos_of_mem_Ioo
    (show x ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hp⟩)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.sin_le hx)),abs_of_nonneg hx]
  linarith [(le_div_iff₀ hc).mp he]

theorem sin_control {x ε : ℝ} (he : |x| ≤ ε) (hp : |x| < Real.pi / 2) :
    |Real.sin x - x| ≤ ε * (1 - Real.cos x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (Real.cos_le_one _)))
  rcases le_total 0 x with h | h
  · exact sin_control_pos h ((le_abs_self x).trans_lt hp)
  · have e := sin_control_pos (neg_nonneg.mpr h) ((neg_le_abs x).trans_lt hp)
    rwa [Real.sin_neg,Real.cos_neg,abs_neg,neg_sub_neg,abs_sub_comm] at e

variable {D : Type} [Fintype D] [DecidableEq D]

def phases (r : Weights D) : K D := fun i => phaseRot (r i)

theorem phases_act (r : Weights D) (T : Four D) (x : Port → D) :
    rotate (phases r) T x = T x * cis (exponent r x) := by
  let w : Port → ℝ := fun p => if p.2 then -r p.1 (x p) else r p.1 (x p)
  have he : ∑ p, w p = exponent r x := by
    simp [w, exponent, Fintype.sum_prod_type, sub_eq_add_neg, add_comm]
  have hk (p : Port) (i : D) :
      kernel (fun a => unit (phases r a)) p (x p) i =
      if x p = i then cis (w p) else 0 := by
    rcases p with ⟨a, _|_⟩ <;>
      simp only [kernel,phases,phaseRot,unit,w,Matrix.diagonal_apply,ite_true,Bool.false_eq_true,
        ite_false,cis_neg,apply_ite star,star_zero]
  simp only [rotate,act,hk,Fintype.prod_ite_zero,← funext_iff]
  simp [cis,← he,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

theorem phases_overlap (r : Weights D) (T : Four D) :
    overlap T T (phases r) = ∑ x, (Complex.normSq (T x) : ℂ) * cis (exponent r x) := by
  simp only [overlap,hsPair,phases_act,← mul_assoc]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm (star _), Complex.star_def,Complex.mul_conj]

theorem phases_gap (r : Weights D) (T : Four D) :
    gap T (phases r) =
      ∑ x, (1 - Real.cos (exponent r x)) * Complex.normSq (T x) := by
  simp only [gap,phases_overlap, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero,cis,Complex.exp_ofReal_mul_I_re,
    sub_mul,one_mul,Finset.sum_sub_distrib,energy]
  simp only [mul_comm]

theorem phases_control {T : Four D} (hb : Balanced T) (r : Weights D) (ε : ℝ)
    (hk : ∀ x, |exponent r x| ≤ ε ∧ |exponent r x| < Real.pi / 2) :
    |(overlap T T (phases r)).im| ≤ ε * gap T (phases r) := by
  have he : (overlap T T (phases r)).im =
      ∑ x, (Real.sin (exponent r x) - exponent r x) * Complex.normSq (T x) := by
    simp only [phases_overlap,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,cis,Complex.exp_ofReal_mul_I_im,
      sub_mul,Finset.sum_sub_distrib,mean_zero T hb,sub_zero]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he,phases_gap,Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul,abs_of_nonneg (Complex.normSq_nonneg _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sin_control (hk x).1 (hk x).2) (Complex.normSq_nonneg _)

theorem relative_overlap (T : Four D) (u v : K D) :
    overlap (rotate v⁻¹ T) (rotate v⁻¹ T) (v⁻¹ * u * v) = overlap T T u := by
  unfold overlap
  rw [← rot_mul,mul_inv_cancel_right,rot_mul,pair_rot]

theorem local_control {T : Four D} (hb : Balanced T) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ u : K D in 𝓝 1, |(overlap T T u).im| ≤ ε * gap T u := by
  let a := min ε (Real.pi/2) / 4
  have ha : 0 < a := by unfold a; have h := Real.pi_pos; positivity
  have h : ∀ᶠ u : K D in 𝓝 1, ∀ i, ∃ (W : Rot D) (s : D → ℝ),
      (∀ j, |s j| < a) ∧ W⁻¹ * u i * W = phaseRot s := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).tendsto (1 : K D)).eventually (phase_near ha)
  filter_upwards [h] with u hu
  choose v r hr heq using hu
  have h₁ (x : Port → D) : |exponent r x| ≤ ε ∧ |exponent r x| < Real.pi / 2 := by
    have h₂ (i : Bool) : |r i (x (i,false)) - r i (x (i,true))| < a+a :=
      (abs_sub ..).trans_lt (add_lt_add (hr _ _) (hr _ _))
    have h₃ : |exponent r x| < min ε (Real.pi/2) := by
      rw [exponent,Fintype.sum_bool]
      exact (abs_add_le _ _).trans_lt ((add_lt_add (h₂ true) (h₂ false)).trans_eq (by unfold a; ring))
    exact ⟨(lt_min_iff.mp h₃).1.le,(lt_min_iff.mp h₃).2⟩
  have h₂ : v⁻¹ * u * v = phases r := funext heq
  have e := phases_control (rotate_balanced hb v⁻¹) r ε h₁
  rw [← h₂, gap, relative_overlap, rotate_energy] at e
  exact e

end Holant.Gauge
