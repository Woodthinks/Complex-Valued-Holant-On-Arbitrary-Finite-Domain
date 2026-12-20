import Holant.MachineFibreSeedDetector

/-! An inverse-paired projector supplies a projective representative over
the smaller field via any live column. Its inverse has reciprocal scale. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix
open scoped Classical

variable {J Ω E : Type} [Field J] [Field Ω] [Fintype E] [DecidableEq E]
  (θ : J →+* Ω)

omit [DecidableEq E] in
theorem projector_lift (A R : Matrix E E J) :
    (projector A R).map θ = projector (A.map θ) (R.map θ) := by
  ext a b
  simp only [projector,Matrix.map_apply,Matrix.of_apply,map_mul,map_inv₀,map_natCast]

omit [DecidableEq E] in
theorem projector_scale (A R : Matrix E E Ω) {c : Ω} (nz : c ≠ 0) :
    projector (c • A) (c⁻¹ • R) = projector A R := by
  ext a b
  simp only [projector,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  calc
    _ = ((Fintype.card E : Ω)⁻¹ * A a.1 a.2 * R b.2 b.1) * (c * c⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ nz,mul_one]

theorem column_scale [Nonempty E] {A R : Matrix E E Ω} (unit : (Fintype.card E : Ω) ≠ 0)
    (inverse : R * A = 1) {P : Matrix (E × E) (E × E) J} (lift : P.map θ = projector A R) :
    ∃ (A₀ : Matrix E E J) (c : Ω),c ≠ 0 ∧ A₀.map θ = c • A := by
  have nz : R ≠ 0 := by
    intro zero
    rw [zero,zero_mul] at inverse
    exact zero_ne_one inverse
  have someEntry : ∃ a b,R a b ≠ 0 := by
    by_contra! zero
    exact nz (Matrix.ext zero)
  obtain ⟨a,b,live⟩ := someEntry
  refine ⟨Matrix.of fun i l => P (i,l) (b,a),(Fintype.card E : Ω)⁻¹ * R a b,
    mul_ne_zero (inv_ne_zero unit) live,?_⟩
  ext x y
  have eq := congrArg (fun M : Matrix (E × E) (E × E) Ω => M (x,y) (b,a)) lift
  change θ (P (x,y) (b,a)) = ((Fintype.card E : Ω)⁻¹ * R a b) * A x y
  exact eq.trans (show (Fintype.card E : Ω)⁻¹ * A x y * R a b = _ from by ac_rfl)

theorem descended_inverse {A R : Matrix E E Ω} (inverse : R * A = 1)
    {A₀ : Matrix E E J} {c : Ω} (nz : c ≠ 0) (scale : A₀.map θ = c • A) :
    ∃ R₀ : Matrix E E J,R₀ * A₀ = 1 ∧ R₀.map θ = c⁻¹ • R := by
  have pair : (c⁻¹ • R) * A₀.map θ = 1 := by
    rw [scale,Matrix.smul_mul,Matrix.mul_smul,inverse,smul_smul,inv_mul_cancel₀ nz,one_smul]
  have unit : IsUnit A₀.det := by
    have prod := congrArg Matrix.det pair
    rw [Matrix.det_mul,Matrix.det_one,← show θ A₀.det = (A₀.map θ).det from θ.map_det A₀] at prod
    refine isUnit_iff_ne_zero.mpr fun zero => ?_
    rw [zero,map_zero,mul_zero] at prod
    exact zero_ne_one prod
  have left : A₀⁻¹ * A₀ = 1 := Matrix.nonsing_inv_mul _ unit
  have lifted : (A₀⁻¹).map θ * A₀.map θ = 1 := by
    rw [← Matrix.map_mul,left]
    exact map_one θ.mapMatrix
  exact ⟨_,left,left_inv_eq_right_inv lifted (mul_eq_one_comm.mp pair)⟩

end Holant.Oracle.Chart.Seed
