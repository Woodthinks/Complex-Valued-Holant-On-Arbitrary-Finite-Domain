import Holant.ScalarCharacter
import Holant.ScalarUnits
import Holant.ChannelFlagGaussContent
import Holant.EmpiricalPhase
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A common phase correction at a chosen place. A generalized
inverse over the rationals respects all integral relations at once.
It works also when all complex phases have order zero at the place. -/
set_option autoImplicit false
noncomputable section
namespace Holant.PhaseFlow
open Channel Channel.Filtration.Local Pauli.Display
open scoped Classical

theorem section_map (L : ℝ →ₗ[ℚ] ℝ) :
    ∃ T : ℝ →ₗ[ℚ] ℝ, ∀ x, L (T (L x)) = L x := by
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective L.rangeRestrict
    L.range_rangeRestrict
  obtain ⟨T,hT⟩ := r.exists_extend
  refine ⟨T,fun x => ?_⟩
  have he : T (L x) = r (L.rangeRestrict x) := LinearMap.congr_fun hT (L.rangeRestrict x)
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hr (L.rangeRestrict x))

theorem angle_of_phase {z : ℂ} (hz : star z * z = 1) : angleUnit z.arg = z := by
  have h := (phase_norm z).mp hz
  rw [Complex.normSq_eq_norm_sq,pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)] at h
  have e := Complex.norm_mul_exp_arg_mul_I z
  rw [h,Complex.ofReal_one,one_mul] at e
  exact e

theorem angle_add (a b : ℝ) : angleUnit (a+b) = angleUnit a * angleUnit b := by
  rw [angleUnit,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl

theorem angle_neg (a : ℝ) : angleUnit (-a) = (angleUnit a)⁻¹ := by
  rw [angleUnit,Complex.ofReal_neg,neg_mul,Complex.exp_neg]; rfl

variable {k : Type} [Field k] (v : Descent.Place k) {p : ℕ} [CharP k p] (hp : p.Prime)

theorem zero_order (hv : v.Rational p) {z : ℂ} (hz : z ≠ 0) :
    Character.order v hp z = 0 ↔ v.A.valuation z = 1 := by
  change (v.totalOrd hp z : ℝ) = 0 ↔ _
  rw [Rat.cast_eq_zero]
  obtain ⟨q,hq⟩ := hv z hz
  constructor
  · intro e
    rw [v.totalOrd_has hp hz hq] at e
    simpa [Descent.Place.Has,e,Descent.power_zero] using hq
  intro e
  apply v.totalOrd_has hp hz
  simp [Descent.Place.Has,e,Descent.power_zero]

theorem unwind (hv : v.Rational p) :
    ∃ T : ℝ →ₗ[ℚ] ℝ, ∀ z : ℂ, star z * z = 1 →
      UnitPhase v (angleUnit (T (Character.order v hp z)) * z) := by
  let L := v.realLinear hp Complex.I
  have ho (x : ℝ) : Character.order v hp (angleUnit x) = L x := by
    change (v.totalOrd hp (Complex.exp _) : ℝ) = _
    rw [v.totalOrd_exp hp]; rfl
  obtain ⟨T,hT⟩ := section_map L
  refine ⟨-T,fun z hz => ?_⟩
  have ha := angle_of_phase hz
  let t := (-T) (Character.order v hp z)
  have h₀ : angleUnit t ≠ 0 := Complex.exp_ne_zero _
  have h₁ := right_ne_zero_of_mul (hz.trans_ne one_ne_zero)
  refine ⟨?_,(zero_order v hp hv (mul_ne_zero h₀ h₁)).mp ?_⟩
  · change star (angleUnit t * z) * _ = _
    rw [star_mul,mul_assoc,← mul_assoc (star (angleUnit t)),angleUnit_star,one_mul,hz]
  rw [(Character.order v hp).mul h₀ h₁,ho]
  unfold t
  rw [← ha,ho,LinearMap.neg_apply,map_neg,hT,neg_add_cancel]

end Holant.PhaseFlow
