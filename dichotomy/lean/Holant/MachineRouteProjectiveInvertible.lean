import Holant.ClassicalAlong
import Holant.MachineRouteProjectiveProbe

/-! A live integral pair is invertible after reduction when it is
projectively proportional to a normalized pair with live entries. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Classical

variable {A B K : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Field K]
  (π : Descent.Place K) (F : Matrix A B π.A) (U : Matrix A B ℂ)
  (P : Matrix A B K) (Q : Matrix B A K)

theorem live_projective_pair_invertible
    (along : Along π U P) (paired : P * Q = 1 ∧ Q * P = 1)
    (entries : ∀ a b,U a b ≠ 0 → P a b ≠ 0)
    (scalar : ∃ c : ℂ,c ≠ 0 ∧ U = c • F.map π.A.subtype)
    (live : F.map π.reduce ≠ 0) :
    ∃ R : Matrix B A K,F.map π.reduce * R = 1 ∧ R * F.map π.reduce = 1 := by
  obtain ⟨c,hc,eq⟩ := scalar
  obtain ⟨lift,liftSource,liftResidue⟩ := along
  have entry : ∃ a b,π.reduce (F a b) ≠ 0 := by
    by_contra none
    apply live
    ext a b
    exact not_not.mp (fun hz => none ⟨a,b,hz⟩)
  obtain ⟨a,b,ha⟩ := entry
  have sourceLive : π.A.subtype (F a b) ≠ 0 := by
    intro zero
    have integral : F a b = 0 := π.A.subtype_injective (zero.trans (map_zero _).symm)
    exact ha (by simp [integral])
  have uLive : U a b ≠ 0 := by
    rw [eq]
    exact mul_ne_zero hc sourceLive
  have pLive : P a b ≠ 0 := entries a b uLive
  have cross : ∀ x y,(F.map π.reduce) x y * P a b =
      (F.map π.reduce) a b * P x y := by
    intro x y
    have integral : F x y * lift a b = F a b * lift x y := by
      apply π.A.subtype_injective
      have lxy : π.A.subtype (lift x y) = U x y := congrFun (congrFun liftSource x) y
      have lab : π.A.subtype (lift a b) = U a b := congrFun (congrFun liftSource a) b
      rw [map_mul,map_mul,lxy,lab,eq]
      simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    have h := congrArg π.reduce integral
    rw [map_mul,map_mul] at h
    rw [← liftResidue]
    exact h
  let s := (F.map π.reduce) a b / P a b
  have sLive : s ≠ 0 := div_ne_zero ha pLive
  have relation : F.map π.reduce = s • P := by
    ext x y
    simp only [Matrix.smul_apply,smul_eq_mul,s]
    rw [div_mul_eq_mul_div,eq_div_iff pLive]
    exact cross x y
  refine ⟨s⁻¹ • Q,?_ ,?_⟩
  · rw [relation,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ sLive,
      one_smul,paired.1]
  · rw [relation,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ sLive,
      one_smul,paired.2]

end Holant.Oracle.Chart.Transfer
