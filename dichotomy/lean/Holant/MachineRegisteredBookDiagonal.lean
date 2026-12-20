import Holant.MachineRegisteredBookRotation

/-! A product of local phases cancels against the reciprocal phases
on the dual side. Only the global unit changes the two scalars. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section

namespace Holant.Pauli.Change.Coefficients
open Matrix Channel Oracle.Chart Descent
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {ν : Place K} {f : Config D → ℂ} {C : ∀ i,Op (D i)}

variable (c : ν.Aˣ) (h : ∀ i,D i → ν.Aˣ)

def slotWeight (z : Config D) : ν.Aˣ := c * ∏ i,h i (z i)

def slotFrame (C : ∀ i,Op (D i)) (i : I) : Op (D i) :=
  Matrix.diagonal (fun u => ν.A.subtype (h i u).val) * C i

theorem frame_action (C : ∀ i,Op (D i)) (w : Config D → ℂ) (z : Config D) :
    (Weyl.kron (slotFrame h C) *ᵥ w) z =
      ν.A.subtype (∏ i,h i (z i)).val * (Weyl.kron C *ᵥ w) z := by
  have prod : (∏ i,h i (z i)).val = ∏ i,(h i (z i)).val := map_prod (Units.coeHom ν.A) _ _
  simp only [prod,map_prod,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Weyl.kron,Matrix.of_apply,slotFrame,Matrix.diagonal_mul,Finset.prod_mul_distrib,
    mul_assoc]

variable (Q : Coefficients ν f C)

def scaledPrimal (z : Config D) : ν.A := (slotWeight c h z).val * Q.primal z

def scaledDual (z : Config D) : ν.A := ((slotWeight c h z)⁻¹).val * Q.dual z

omit [(i : I) → DecidableEq (D i)] in
theorem scaled_mass :
    scaledDual c h Q ⬝ᵥ scaledPrimal c h Q = Q.dual ⬝ᵥ Q.primal := by
  apply Finset.sum_congr rfl
  intro z _
  have cancel : ((slotWeight c h z)⁻¹).val * (slotWeight c h z).val = 1 :=
    (slotWeight c h z).inv_val
  rw [scaledDual,scaledPrimal,mul_mul_mul_comm,cancel,one_mul]

theorem scaled_source : ∃ a : ℂ,ν.A.subtype ∘ scaledPrimal c h Q =
    a • (Weyl.kron (slotFrame h C) *ᵥ f) := by
  obtain ⟨a,eq⟩ := Q.source
  refine ⟨ν.A.subtype c.val * a,funext fun z => ?_⟩
  have pulled : ν.A.subtype (Q.primal z) = a * (Weyl.kron C *ᵥ f) z := congrFun eq z
  simp only [Function.comp_apply,scaledPrimal,slotWeight,Units.val_mul,map_mul,pulled,
    Pi.smul_apply,smul_eq_mul,frame_action]
  ac_rfl

theorem scaled_pair : ∃ a : ℂ,∀ w : Config D → ℂ,
    (ν.A.subtype ∘ scaledDual c h Q) ⬝ᵥ (Weyl.kron (slotFrame h C) *ᵥ w) =
      a * (star f ⬝ᵥ w) := by
  obtain ⟨a,eq⟩ := Q.pair
  refine ⟨ν.A.subtype (c⁻¹).val * a,fun w => ?_⟩
  rw [mul_assoc,← eq,dotProduct,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  let b := ∏ i,h i (z i)
  have cancel : ν.A.subtype ((slotWeight c h z)⁻¹).val * ν.A.subtype b.val =
      ν.A.subtype (c⁻¹).val := by
    have identity : (slotWeight c h z)⁻¹ * b = c⁻¹ := by
      change (c * b)⁻¹ * b = c⁻¹
      rw [mul_inv,mul_assoc,inv_mul_cancel, mul_one]
    rw [← map_mul,← Units.val_mul,identity]
  rw [Function.comp_apply,scaledDual,map_mul,frame_action,mul_mul_mul_comm,cancel]
  rfl

def rephase : Coefficients ν f (slotFrame h C) where
  primal := scaledPrimal c h Q
  dual := scaledDual c h Q
  mass := by rw [scaled_mass]; exact Q.mass
  source := scaled_source c h Q
  pair := scaled_pair c h Q

end Holant.Pauli.Change.Coefficients
