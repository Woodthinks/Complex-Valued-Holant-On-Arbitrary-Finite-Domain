import Framework.Projective

/-! A projectively periodic matrix whose trace tests agree with a nonzero scalar has that scalar as its actual value. This uses the cyclic average from the projective finiteness proof. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Visible
open Matrix Projective

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
variable {X Y : Matrix D D ℂ} {c : ℂ}

theorem periodic_scalar (p : FiniteOrder X) (hc : c ≠ 0)
    (h : ∀ k : ℕ, trace (X^k)=c^k * trace (1 : Matrix D D ℂ)) : X=c • 1 := by
  have H (n : ℕ) : trace ((c⁻¹ • X)^n)=trace (1 : Matrix D D ℂ) := by
    rw [smul_pow,trace_smul,h,smul_eq_mul,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hc)]
  obtain ⟨k,hk,z,_,e⟩ := p
  have B : Torsion.Period (c⁻¹ • X) := by
    refine ⟨k,hk,?_⟩
    have g := H k
    rw [smul_pow,e,smul_smul,trace_smul,smul_eq_mul,Matrix.trace_one] at g
    have t : (c⁻¹)^k * z=1 :=
      mul_right_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr Fintype.card_pos.ne')
        (g.trans (one_mul _).symm)
    rw [smul_pow,e,smul_smul,t,one_smul]
  rw [← B.eq_one H,smul_smul,mul_inv_cancel₀ hc,one_smul]

omit [Nonempty D] in
theorem moments (h : ∀ n : ℕ, trace ((X-c • 1)*X^n)=0) (k : ℕ) :
    trace (X^k)=c^k*trace (1 : Matrix D D ℂ) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_mul]
  | succ k ih =>
    have s := h k
    rw [sub_mul,Matrix.smul_mul,one_mul,trace_sub,trace_smul,smul_eq_mul,sub_eq_zero] at s
    rw [pow_succ',s,ih,pow_succ',mul_assoc]

end Holant.Framework.Visible
