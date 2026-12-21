import Framework.PortCoordinates
import Framework.Symmetric

/-! Choosing columns in the reachable space that present its nondegenerate quotient. The ambient space may be zero and the chosen subspace may be totally isotropic. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Reached
open Matrix Module
variable {D : Type} [Fintype D] [DecidableEq D]

structure Frame (W : Submodule ℂ (D → ℂ)) (n : ℕ) where
  A : Matrix D D ℂ
  H : Matrix D (Fin n) ℂ
  image (x : D → ℂ) : A *ᵥ x ∈ W
  fixed (x : D → ℂ) : x ∈ W → A *ᵥ x=x
  inside : A*H=H
  orth : Hᵀ*H=1
  capture : Aᵀ*(H*Hᵀ)*A=Aᵀ*A

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq R]
variable (X : Matrix D L ℂ) (Y : Matrix L R ℂ) (C : Matrix R L ℂ)
variable (h : Y*Yᵀ=Xᵀ*X) (k : C*Y=1)
include h k

omit [DecidableEq D] in
theorem gram : (X*Cᵀ)ᵀ*(X*Cᵀ)=1 := by
  rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc C Xᵀ X,← h,
    ← Matrix.mul_assoc,k,Matrix.one_mul,← transpose_mul,k,transpose_one]

omit [DecidableEq D] in
theorem lift : Xᵀ*((X*Cᵀ)*(X*Cᵀ)ᵀ)*X=Xᵀ*X := by
  have l : Xᵀ*(X*Cᵀ)=Y := by
    rw [← Matrix.mul_assoc,← h,Matrix.mul_assoc,← transpose_mul,k,transpose_one,Matrix.mul_one]
  have t := congrArg Matrix.transpose l
  rw [transpose_mul,transpose_transpose] at t
  rw [← Matrix.mul_assoc Xᵀ,l,Matrix.mul_assoc,t,h]

omit [DecidableEq D] in
theorem capture (P : Matrix L D ℂ) :
    (X*P)ᵀ*((X*Cᵀ)*(X*Cᵀ)ᵀ)*(X*P)=(X*P)ᵀ*(X*P) := by
  rw [transpose_mul,Matrix.mul_assoc Pᵀ,Matrix.mul_assoc Pᵀ,← Matrix.mul_assoc _ X P,
    lift X Y C h k,Matrix.mul_assoc Pᵀ,Matrix.mul_assoc]

end Holant.Framework.Reached
