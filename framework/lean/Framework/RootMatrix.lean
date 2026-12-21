import Framework.RootStep

/-! Every invertible complex matrix has a square root that is polynomial in the matrix, and hence respects its commutant and any transpose adjoint fixing it. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.Roots
open Polynomial Matrix

variable {D : Type} [Fintype D] [DecidableEq D]
variable {M N B : Matrix D D ℂ}

theorem lift (u : IsUnit M) : ∃ p : ℂ[X], aeval M p * aeval M p=M := by
  have n (x) (e : x ∈ M.charpoly.roots) : x ≠ 0 := by
    rintro rfl
    rw [mem_roots (charpoly_monic _).ne_zero,IsRoot.def] at e
    have k := ((isUnit_iff_isUnit_det M).mp u).ne_zero
    rw [det_eq_sign_charpoly_coeff,coeff_zero_eq_eval_zero,e,mul_zero] at k
    contradiction
  obtain ⟨p,t⟩ := monic _ n
  rw [← (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic] at t
  obtain ⟨q,h⟩ := t
  have k := congrArg (aeval M) h
  rw [map_sub,map_pow,aeval_X,map_mul,aeval_self_charpoly,zero_mul,sub_eq_zero,sq] at k
  exact ⟨p,k⟩

theorem move (h : M*B=B*N) (p : ℂ[X]) :
    aeval M p*B = B*aeval N p := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [aeval_C,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one]
  | add p q a b => rw [map_add,map_add,Matrix.add_mul,Matrix.mul_add,a,b]
  | monomial n a e =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul (aeval N),aeval_X,aeval_X,Matrix.mul_assoc,h,
      ← Matrix.mul_assoc,e,Matrix.mul_assoc]

theorem adjoint (h : Mᵀ*B=B*M) (p : ℂ[X]) :
    (aeval M p)ᵀ*B=B*aeval M p := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [aeval_C,Algebra.algebraMap_eq_smul_one,transpose_smul,transpose_one,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  | add p q a b => rw [map_add,transpose_add,Matrix.add_mul,Matrix.mul_add,a,b]
  | monomial n a e =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,transpose_mul,Matrix.mul_assoc,e,
      ← Matrix.mul_assoc,h,Matrix.mul_assoc]
    have t := congrArg (aeval M) (mul_comm X (C a*X^n))
    rw [map_mul,map_mul (aeval M) (C a*X^n) X,aeval_X] at t
    rw [t]

theorem square (h : Mᵀ*B=B*M) (u : IsUnit M) :
    ∃ S : Matrix D D ℂ, S*S=M ∧ IsUnit S ∧ Sᵀ*B=B*S ∧
      ∀ A, M*A=A*M → S*A=A*S := by
  obtain ⟨p,k⟩ := lift u
  have i : IsUnit (aeval M p) := isUnit_of_mul_isUnit_left (k.symm ▸ u : IsUnit (aeval M p*aeval M p))
  exact ⟨_,k,i,adjoint h p,fun _ m => move m p⟩

end Holant.Framework.Roots
