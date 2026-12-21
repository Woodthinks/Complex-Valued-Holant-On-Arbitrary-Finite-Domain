import Framework.Projector

/-! An inverse inside an idempotent corner is the same stable inverse obtained by interpolation. This gives an explicit formula even when the ambient matrix is singular. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Chain
open Matrix

variable {R : Type} [Ring R] [Algebra ℂ R]
variable {T U W P : R} {n : ℕ}

omit [Algebra ℂ R] in
theorem positive_cancel (t : T*P=T) (h : T*W=P) (k : ℕ) :
    T^(k+1)*W^(k+1)=P := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',pow_succ W,← mul_assoc,mul_assoc T,ih,t,h]

theorem Stable.corner (a : Stable T U n) (t : T*P=T)
    (h : T*W=P) (b : P*W=W) : U=W := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.pos.ne'
  have p : (U*T)*P=P := by
    have e := congrArg (· * W^(k+1)) (a.acts (k := k+1) le_rfl)
    rwa [mul_assoc,positive_cancel t h] at e
  have u : U*P=U := by
    have g (x : R) (s : x ∈ tailSpan (T ^ ·) (k+1)) : x*P=x := by
      induction s using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m,hm,rfl⟩ := hx
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (show m ≠ 0 from (lt_of_lt_of_le (Nat.succ_pos k) hm).ne')
        change T^(j+1)*P=T^(j+1)
        rw [pow_succ,mul_assoc,t]
      | zero => rw [zero_mul]
      | add _ _ _ _ l r => rw [add_mul,l,r]
      | smul _ _ _ l => rw [smul_mul_assoc,l]
    exact g U a.support
  have w : U*T=P := by rwa [mul_assoc,t] at p
  calc U = U*P := u.symm
       _ = U*T*W := by rw [mul_assoc,h]
       _ = W := by rw [w,b]

end Holant.Framework.Chain
