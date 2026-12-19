import Holant.SharedModes
import Holant.SharedSubstitute

/-!
# A positive operator for the conditional logarithm

Tracing the joint support projection against the opposite marginal
gives one eigenvalue per shared Schmidt coordinate. This single operation
replaces a real-parameter family of partial traces.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y I : Type} [Fintype X] [Fintype Y]

namespace Blocks
variable (M : Blocks X Y)

def factor (s : M.AB) : ℂ := M.p.mass s.1 * (M.eta s.1).mass s.2.1 ^ 2

def correction := M.L.diagonal M.factor

theorem factor_ne (s : M.AB) : M.factor s ≠ 0 :=
  mul_ne_zero (M.p.mass_ne_zero _) (pow_ne_zero _ ((M.eta _).mass_ne_zero _))

theorem correction_psd : M.correction.PosSemidef := by
  refine (M.L.diagonal_nonneg _ (fun i => ?_)).posSemidef
  simp only [factor,Amplitudes.mass,Amplitudes.coeff,← Complex.ofReal_pow,
    ← Complex.ofReal_mul]
  exact Complex.nonneg_iff.mpr ⟨by simp only [Complex.ofReal_re]; positivity,rfl⟩

theorem correction_commutes : Commute M.correction (left M.rho) := by
  rw [Commute,SemiconjBy,correction,M.left_rho,M.L.diagonal_product,M.L.diagonal_product]
  exact congrArg _ (funext fun i => mul_comm _ _)

variable [DecidableEq X]

theorem correction_pd (h : (left M.rho).PosDef) : M.correction.PosDef := by
  refine M.correction_psd.posDef_iff_isUnit.mpr ?_
  have hu : IsUnit (left M.rho) := h.isUnit
  rw [M.left_rho] at hu
  let b := M.L.diagonal fun i => M.leftWeight i / M.factor i
  have hb : M.correction * b = M.L.diagonal M.leftWeight := by
    unfold correction b
    rw [M.L.diagonal_product]
    exact congrArg _ (funext fun i => mul_div_cancel₀ _ (M.factor_ne i))
  have he : IsUnit (M.correction * b) := hb.symm ▸ hu
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_mul] at he
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left he)

variable [DecidableEq Y]

theorem spectral_support :
    powerAt M.rho_pos 0 = M.spectrum.diagonal 1 := by
  symm
  apply SupportOf.eq_powerAt
  rw [M.spectral]
  exact M.spectrum.support M.eigenvalue M.eigenvalue_ne

omit [DecidableEq Y] in
theorem trace_mode (i : Fin M.n) (b : M.B i) (c : M.C i) :
    left (((1 : Op X) ⊗ₖ right M.rho) * M.spectrum.unit ⟨i,b,c⟩ ⟨i,b,c⟩) =
      (M.theta i).mass c • ∑ a : M.A i, M.factor ⟨i,a,b⟩ • M.L.unit ⟨i,a,b⟩ ⟨i,a,b⟩ := by
  rw [M.eigenunit,M.right_rho]
  simp only [Matrix.mul_sum,Matrix.mul_smul,pair,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Frame.diagonal_mul,Matrix.kronecker_smul,left_sum,left_smul,left_tensor,Frame.unit_trace]
  simp only [Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq,and_true,true_and,ite_smul,
    one_smul,zero_smul,smul_ite,smul_zero,Finset.sum_ite_eq,mem_univ,ite_true,
    Finset.smul_sum,smul_smul]
  refine sum_congr rfl fun a _ => ?_
  apply congrArg (· • M.L.unit ⟨i,a,b⟩ ⟨i,a,b⟩)
  simp only [factor,rightWeight,Amplitudes.mass]
  ring

theorem correction_eq :
    left (((1 : Op X) ⊗ₖ right M.rho) * powerAt M.rho_pos 0) = M.correction := by
  rw [M.spectral_support,Frame.diagonal,Fintype.sum_sigma,
    correction,Frame.diagonal,Fintype.sum_sigma]
  simp only [Pi.one_apply,one_smul,Matrix.mul_sum,left_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  simp only [M.trace_mode,← sum_smul,Amplitudes.total,one_smul]

end Blocks
end Holant.Channel
