import Framework.Order

/-! The periodic-ratio case gives a nonzero nilpotent after a single
power and a scalar normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace Holant.Framework.Unipotent
open Matrix Polynomial
variable {D : Type} [Fintype D] [DecidableEq D] {T : Matrix D D ℂ}

theorem moments (h : ∀ k : ℕ, trace (T^k) = (Fintype.card D : ℂ)) (p : ℂ[X]) :
    trace (aeval T p) = (Fintype.card D : ℂ) * p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,trace_add,eval_add,hp,hq,mul_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,
      map_pow,aeval_X,Matrix.smul_mul,Matrix.one_mul,trace_smul,h,smul_eq_mul,eval_mul,
      eval_C,eval_pow,eval_X,one_pow,mul_one,mul_comm]

theorem nilpotent (h : ∀ k : ℕ, trace (T^k) = (Fintype.card D : ℂ)) :
    IsNilpotent (T-1) := by
  refine ⟨_,nilpotent_of_traces (fun k hk => ?_)⟩
  have t := moments h ((X-1)^k)
  rw [map_pow,map_sub,aeval_X,map_one,eval_pow,eval_sub,eval_X,eval_one,
    sub_self,zero_pow hk.ne',mul_zero] at t
  exact t

variable [Nonempty D]

theorem reduce (u : IsUnit T) (h : Spectral.Periodic T)
    (o : ¬ Projective.FiniteOrder T) :
    ∃ (n : ℕ) (c : ℂ) (N : Matrix D D ℂ) (a : ℕ), 0 < n ∧ c ≠ 0 ∧
      c • T^n = N + 1 ∧ 0 < a ∧ N^a ≠ 0 ∧ N^(a+1) = 0 := by
  obtain ⟨n,hn,c,hc,e⟩ := Projective.common u h
  let M := c⁻¹ • T^n
  have hm (k : ℕ) : trace (M^k) = (Fintype.card D : ℂ) := by
    obtain ⟨x,ex,hx⟩ := Spectrum.exists_traceSpectrum T
    have all (i : D) : x i ^ n = c := e (x i) (Projective.root.mp (by
      rw [hx,Multiset.mem_map]; exact ⟨i,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩))
    unfold M
    rw [smul_pow,trace_smul,smul_eq_mul,← pow_mul,ex,Finset.mul_sum]
    simp only [pow_mul,all,← mul_pow,inv_mul_cancel₀ hc,one_pow,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one]
  let N := M-1
  have nz : N ≠ 0 := by
    intro z
    apply o
    exact ⟨n,hn,c,hc,by rw [← (show M=1 from sub_eq_zero.mp z)]; exact (smul_inv_smul₀ hc _).symm⟩
  have nil : IsNilpotent N := nilpotent hm
  have z := pow_nilpotencyClass nil
  have lt : 1 < nilpotencyClass N := by
    by_contra! l
    exact nz (by simpa only [pow_one] using pow_eq_zero_of_le l z)
  exact ⟨n,c⁻¹,N,nilpotencyClass N-1,hn,inv_ne_zero hc,(sub_add_cancel M 1).symm,
    by omega,pow_pred_nilpotencyClass nil,by rw [Nat.sub_add_cancel lt.le,z]⟩

end Holant.Framework.Unipotent
