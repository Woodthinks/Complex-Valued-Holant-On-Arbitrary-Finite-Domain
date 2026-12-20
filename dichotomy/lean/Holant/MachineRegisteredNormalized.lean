import Holant.MachineRegisteredExpectation
import Holant.ClassicalToralShift

/-! Normalized matrix coefficients are unchanged by unitary transport
and by tensoring the ket with a spectator on which the action is the
identity. We track the eigenvector implication at the same time. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace Holant.Quadratic.Follows
open Matrix Channel
open scoped Classical ComplexOrder

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def dualOf (v : X → ℂ) := (star v ⬝ᵥ v)⁻¹ • star v

theorem dualOf_norm {v : X → ℂ} (hv : v ≠ 0) : dualOf v ⬝ᵥ v = 1 := by
  rw [dualOf,smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ (dotProduct_star_self_eq_zero.not.mpr hv)]

theorem dualOf_dot (v w : X → ℂ) :
    dualOf v ⬝ᵥ w = (star v ⬝ᵥ w) / (star v ⬝ᵥ v) := by
  rw [dualOf,smul_dotProduct,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem dualOf_eq {v y : X → ℂ} (norm : y ⬝ᵥ v = 1) (c : ℂ) (form : y = c • star v) :
    dualOf v = y := by
  rw [form,smul_dotProduct,smul_eq_mul] at norm
  rw [dualOf,form,eq_inv_of_mul_eq_one_left norm]

variable {v : X → ℂ} {x : Y → ℂ} {M : Op X} {N : Op Y}

theorem transport [DecidableEq X] (U : Matrix Y X ℂ) (iso : Uᴴ * U = 1)
    {c : ℂ} (live : c ≠ 0) (ket : x = c • (U *ᵥ v))
    (action : N *ᵥ (U *ᵥ v) = U *ᵥ (M *ᵥ v)) :
    dualOf x ⬝ᵥ (N *ᵥ x) = dualOf v ⬝ᵥ (M *ᵥ v) ∧
      (Follows x (dualOf x) N ↔ Follows v (dualOf v) M) := by
  have same := eigen_change U Uᴴ iso live ket action
  have preserve (w : X → ℂ) : star (U *ᵥ v) ⬝ᵥ (U *ᵥ w) = star v ⬝ᵥ w := by
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,iso,Matrix.one_mulVec]
  have h : dualOf x ⬝ᵥ (N *ᵥ x) = dualOf v ⬝ᵥ (M *ᵥ v) := by
    rw [dualOf_dot,dualOf_dot,ket,Matrix.mulVec_smul,action,star_smul]
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,preserve]
    rw [← mul_assoc,← mul_assoc c,mul_div_mul_left _ _ (mul_ne_zero live (star_ne_zero.mpr live))]
  refine ⟨h,?_⟩
  unfold Follows
  rw [h,same]

theorem tensor {w : Z → ℂ} (e : X ≃ Y × Z)
    (live : v ≠ 0) (ket : ∀ t,v t = x (e t).1 * w (e t).2)
    (action : ∀ t,(M *ᵥ v) t = (N *ᵥ x) (e t).1 * w (e t).2) :
    dualOf v ⬝ᵥ (M *ᵥ v) = dualOf x ⬝ᵥ (N *ᵥ x) ∧
      (Follows x (dualOf x) N → Follows v (dualOf v) M) := by
  have prod (a : X → ℂ) (b : Y → ℂ) (form : ∀ t,a t = b (e t).1 * w (e t).2) :
      star v ⬝ᵥ a = (star x ⬝ᵥ b) * (star w ⬝ᵥ w) := by
    rw [dotProduct,← e.symm.sum_comp,Fintype.sum_prod_type,dotProduct,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.star_apply,ket,form,Equiv.apply_symm_apply,star_mul']
    ring
  have good : star w ⬝ᵥ w ≠ 0 := by
    intro eq
    apply dotProduct_star_self_eq_zero.not.mpr live
    rw [prod v x ket,eq,mul_zero]
  have h : dualOf v ⬝ᵥ (M *ᵥ v) = dualOf x ⬝ᵥ (N *ᵥ x) := by
    rw [dualOf_dot,dualOf_dot,prod _ _ action,prod _ _ ket,mul_div_mul_right _ _ good]
  refine ⟨h,?_⟩
  intro test
  unfold Follows
  rw [h]
  intro nz
  funext t
  rw [action,congrFun (test nz) (e t).1,Pi.smul_apply,Pi.smul_apply,ket,smul_eq_mul,smul_eq_mul,mul_assoc]

end Holant.Quadratic.Follows
