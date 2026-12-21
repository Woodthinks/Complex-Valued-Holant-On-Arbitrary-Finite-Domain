import Framework.ShortSupport

/-! Restriction of multilinear forms to the short chains uses the inverse of their own restricted metric. No orthogonality of the chosen Jordan chains is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
namespace Holant.Framework.Sliding
open Bond Matrix Structure
variable {D : Type} (J : Chains D) [Fintype D] [DecidableEq D]
variable {I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [Fintype E] [DecidableEq E]
variable (f : (i : I) → Tensor D (r i))
variable (h : ∀ i, 2 ≤ r i → Slides (shift J) (f i))
variable (b : Branch G)

variable (B : Matrix D D ℂ) (i : IsUnit B) (s : (shift J)ᵀ*B=B*shift J)
include i s

theorem intertwine : shift J*B⁻¹=B⁻¹*(shift J)ᵀ := by
  have l := (Matrix.isUnit_iff_isUnit_det _).mp i
  have t := congrArg (fun A => B⁻¹*A*B⁻¹) s
  simpa only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ l,Matrix.one_mul,Matrix.mul_assoc
    (B⁻¹*(shift J)ᵀ) B B⁻¹,Matrix.mul_nonsing_inv _ l,Matrix.mul_one] using t.symm

theorem correct_metric : IsUnit (restrict J B) ∧ (restrict J B)⁻¹=restrict J (B⁻¹) := by
  have k := inverse J s (intertwine J B i s)
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp i))
  exact ⟨⟨⟨_,_,k,mul_eq_one_comm.mp k⟩,rfl⟩,Matrix.inv_eq_right_inv k⟩

include b h in
theorem restriction :
    value (weight G f) (fun _ => B⁻¹)=
      value (weight G (fun i x => f i (fun j => (x j : Short J).val)))
        (fun _ => (restrict J B)⁻¹) := by
  rw [(correct_metric J B i s).2]
  exact eliminates J G f h b (intertwine J B i s)

end Holant.Framework.Sliding
