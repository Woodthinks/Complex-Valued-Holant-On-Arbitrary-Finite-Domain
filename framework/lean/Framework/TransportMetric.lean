import Framework.TransportSlide
import Framework.ShortMetric
import Framework.Insertion

/-! Transport of the bilinear form, inverse form, self-adjointness and all graph contractions. The transpose is algebraic throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Bond Structure
variable {L D : Type} [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
variable {A : Matrix L L ℂ} {S : Matrix D D ℂ} (U : Matrix L D ℂ) (R : Matrix D L ℂ)
variable (u : U*R=1) (v : R*U=1) (a : A*U=U*S)
include u v

theorem forms : Uᵀ*U * (R*Rᵀ)=1 := by
  rw [← Matrix.mul_assoc,Matrix.mul_assoc Uᵀ U R,u,Matrix.mul_one,← transpose_mul,v,transpose_one]

omit v [DecidableEq D] in
theorem transport {I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty)
    [Fintype V] [Fintype E] [DecidableEq E] (f : (i : I) → Tensor L (r i)) :
    value (weight G (change f U)) (fun _ => R*Rᵀ)=G.eval f Empty.elim := by
  rw [pull,as_bonds]
  simp only [← Matrix.mul_assoc,u,Matrix.one_mul,← transpose_mul,transpose_one]

variable (s : Aᵀ=A)
include a s

omit u v [DecidableEq L] [DecidableEq D] in
theorem adjoint : Sᵀ*(Uᵀ*U)=Uᵀ*U*S := by
  rw [← Matrix.mul_assoc,← transpose_mul,← a,transpose_mul,s,Matrix.mul_assoc,a,Matrix.mul_assoc]

theorem inverse_adjoint : S*(R*Rᵀ)=R*Rᵀ*Sᵀ := by
  have t := reverse_matrix U R u v a
  rw [← Matrix.mul_assoc,t,Matrix.mul_assoc R Rᵀ,← transpose_mul,t,transpose_mul,s,
    Matrix.mul_assoc]

end Holant.Framework.Sliding
