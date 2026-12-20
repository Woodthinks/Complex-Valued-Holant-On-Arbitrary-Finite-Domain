import Holant.ClassicalHistoryFilter
import Holant.ClassicalSectorPowerScaling

/-! Positive rescaling of the intrinsic density changes its inverse
root by the reciprocal square root. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {M : Op X}

theorem root_positive_scale (positive : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    root ((c : ℂ) • M) = (Real.sqrt c : ℂ) • root M := by
  have hc' : 0 ≤ (c : ℂ) := by exact_mod_cast hc
  have hs : 0 ≤ (Real.sqrt c : ℂ) := by exact_mod_cast Real.sqrt_nonneg c
  apply (CFC.sqrt_eq_iff _ _ (positive.smul hc').nonneg
    ((root_psd M).smul hs).nonneg).mpr
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,
    Real.mul_self_sqrt hc,root_sq positive]

theorem inverse_root_positive_scale (positive : M.PosDef) {c : ℝ} (hc : 0 < c) :
    (root ((c : ℂ) • M))⁻¹ = (Real.sqrt c : ℂ)⁻¹ • (root M)⁻¹ := by
  have hc' : 0 < (c : ℂ) := by exact_mod_cast hc
  have hs : (Real.sqrt c : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  apply (root_pd (positive.smul hc')).isUnit.mul_right_inj.mp
  rw [Matrix.mul_nonsing_inv _ (root_det (positive.smul hc')),
    root_positive_scale positive.posSemidef hc.le,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ (root_det positive),smul_smul,mul_inv_cancel₀ hs,one_smul]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
theorem filtered_scale (R : Op (X × Y)) (K : Op X) (c d : ℂ) :
    filtered (c • R) (d • K) =
      ((d * star d) * (c * star c) * star (d * star d)) • filtered R K := by
  have pairedScale : paired (d • K) (d • K) = (d * star d) • paired K K := by
    rw [paired,Matrix.conjTranspose_smul,Matrix.transpose_smul,
      Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]
    rfl
  have networkScale : network (c • R) = c • network R := rfl
  unfold filtered
  rw [pairedScale,networkScale]
  simp only [Channel.expand,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  ring

omit [DecidableEq Y] in
theorem filtered_scaled_support (R : Op (X × Y)) (K : Op X)
    {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    powerAt (positivity (c • R) (d • K)) 0 = powerAt (positivity R K) 0 := by
  have live : (d * star d) * (c * star c) * star (d * star d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hd (star_ne_zero.mpr hd))
      (mul_ne_zero hc (star_ne_zero.mpr hc)))
      (star_ne_zero.mpr (mul_ne_zero hd (star_ne_zero.mpr hd)))
  have scaled : (((d * star d) * (c * star c) * star (d * star d)) •
      filtered R K).PosSemidef := by
    rw [← filtered_scale R K c d]
    exact positivity (c • R) (d • K)
  calc
    _ = powerAt scaled 0 := History.power_eq _ _ (filtered_scale R K c d) 0
    _ = _ := Pauli.powerAt_zero_smul (positivity R K) live scaled

omit [DecidableEq Y] in
theorem scaled_density_filtered_support {R : Op (X × Y)} (positive : R.PosSemidef)
    (marginal : (left R).PosDef) {c : ℝ} (hc : 0 < c) :
    powerAt (positivity ((c : ℂ) • R)
      (powerAt (left_pos (positive.smul (by exact_mod_cast hc.le))) (-(1/2)))) 0 =
      powerAt (positivity R (root (left R))⁻¹) 0 := by
  have hc' : 0 < (c : ℂ) := by exact_mod_cast hc
  have live : (c : ℂ) ≠ 0 := hc'.ne'
  have rootLive : (Real.sqrt c : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 hc).ne')
  have inverse : powerAt (left_pos (positive.smul hc'.le)) (-(1/2)) =
      (Real.sqrt c : ℂ)⁻¹ • (root (left R))⁻¹ := by
    rw [History.power_eq _ ((marginal.smul hc').posSemidef) (left_smul _ _) _,
      powerAt_inv_root (marginal.smul hc'),
      inverse_root_positive_scale marginal hc]
  rw [inverse]
  exact filtered_scaled_support R (root (left R))⁻¹ live rootLive

end Holant.Pauli.History
