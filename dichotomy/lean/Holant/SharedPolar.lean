import Holant.SharedCoordinates
import Holant.SharedTilt

/-! Logarithms and centralizers after one positive filter. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Module Gauge Corners Mixing Interpolation
open scoped MatrixOrder ComplexOrder Classical
variable {ι X : Type} [Fintype X] [DecidableEq X]

def filterAt (U : Rot X) (q : X → ℝ) (t : ℝ) : Op X :=
  realRotate U (fun i => Real.exp (t/2*q i))

theorem filter_cancel (U : Rot X) (q : X → ℝ) (t : ℝ) :
    filterAt U q (-t) * filterAt U q t = 1 := by
  rw [filterAt,filterAt,realRotate,realRotate,rotateDiagonal_mul,← rotateDiagonal_one U]
  congr 1
  funext i
  simp [← Complex.exp_add,neg_div]

theorem filtered_density (U : Rot X) (p q : X → ℝ) (t : ℝ) (c : ℂ) :
    (c * star c) • (filterAt U q t * realRotate U p * (filterAt U q t)ᴴ) =
    realRotate U (fun i => Complex.normSq c * (p i * Real.exp (t*q i))) := by
  have he : (filterAt U q t)ᴴ = filterAt U q t := (realRotate_hermitian U _).eq
  rw [he,filterAt,realRotate,realRotate,realRotate,rotateDiagonal_mul,rotateDiagonal_mul,
    ← rotateDiagonal_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self,Complex.star_def]
  rw [show t*q i = t/2*q i+t/2*q i by ring,Real.exp_add,Complex.ofReal_mul]
  ring

theorem log_formula (U : Rot X) (p : X → ℝ) (h : (realRotate U p).PosDef) :
    supportedLog (realRotate U p) = realRotate U (Real.log ∘ p) := by
  rw [log_real h.isHermitian]
  exact functional_eq h.isHermitian.spectral_theorem.symm _

set_option maxHeartbeats 600000 in
theorem filtered_log (U : Rot X) (p q : X → ℝ) (t : ℝ) (c : ℂ)
    (hp : ∀ i, 0 < p i) (hc : c ≠ 0)
    (h : (realRotate U p).PosDef)
    (hf : (realRotate U (fun i => Complex.normSq c * (p i * Real.exp (t*q i)))).PosDef) :
    supportedLog (realRotate U (fun i => Complex.normSq c * (p i * Real.exp (t*q i)))) =
      Real.log (Complex.normSq c) • (1 : Op X) +
      (supportedLog (realRotate U p) + t • realRotate U q) := by
  have hu : realRotate U 1 = 1 := by
    simp only [realRotate, Pi.one_apply,Complex.ofReal_one]
    exact rotateDiagonal_one U
  rw [log_formula _ _ hf,log_formula _ _ h,← hu,← rotate_scale,← rotate_scale,← rotate_add,
    ← rotate_add]
  congr 1
  funext i
  simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  rw [Real.log_mul (Complex.normSq_pos.mpr hc).ne' (mul_pos (hp i) (Real.exp_pos _)).ne',
    Real.log_mul (hp i).ne' (Real.exp_pos _).ne',Real.log_exp]

end Holant.Channel
