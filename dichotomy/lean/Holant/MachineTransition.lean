import Holant.ClassicalCycle

/-!
# Uniform transfer matrices for blocks of varying size

The input and output supports are idempotents in the same ambient
matrix space. A pure step transports by two partial inverses. A
product step forgets everything except the normalized trace.
-/

set_option autoImplicit false
namespace Holant.ClassicalSum.Cycle.Transition
open Matrix

variable {X K : Type} [Field K]
abbrev C (M N : Matrix X X K) := conjugation M N

def Z [Fintype X] (P Q : Matrix X X K) : MapOn X K :=
  Matrix.of fun x y => P x.1 x.2 * Q y.2 y.1 * Q.trace⁻¹

abbrev Y (P : Matrix X X K) := C P P

variable [Fintype X]
structure Support (P : Matrix X X K) : Prop where
  square : P * P = P
  unit : P.trace ≠ 0

structure Pure (P Q M N : Matrix X X K) : Prop where
  right : M * N = P
  left : N * M = Q
  onP : P * M = M
  onQ : Q * N = N

variable (P Q R M N A B : Matrix X X K)

theorem C_mul_C : C M N * C A B = C (M*A) (B*N) := by
  ext x y
  simp only [mul_apply,C,conjugation,of_apply,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem C_mul_Z_explicit : C M N * Z Q R = Z (M*Q*N) R := by
  ext x y
  simp only [mul_apply,C,conjugation,of_apply,Z,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem Z_mul_C_explicit (h : Q.trace = R.trace) :
    Z P Q * C M N = Matrix.of fun x y => P x.1 x.2 * (N*Q*M) y.2 y.1 * R.trace⁻¹ := by
  ext x y
  simp only [mul_apply,C,conjugation,of_apply,Z,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,h]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem Z_mul_Z (h : Support Q) : Z P Q * Z Q R = Z P R := by
  ext x y
  have e : (∑ i, ∑ j, Q i j * Q j i) = Q.trace := by
    simpa only [trace,diag_apply,mul_apply] using congrArg Matrix.trace h.square
  simp only [mul_apply,Z,of_apply,Fintype.sum_prod_type]
  calc
    _ = (∑ i, ∑ j, Q i j * Q j i) * Q.trace⁻¹ *
        (P x.1 x.2 * R y.2 y.1 * R.trace⁻¹) := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    _ = _ := by rw [e,mul_inv_cancel₀ h.unit,one_mul]

theorem C_mul_Z (h : Pure P Q M N) (p : Support P) : C M N * Z Q R = Z P R := by
  rw [C_mul_Z_explicit,← h.left,← Matrix.mul_assoc M N M,Matrix.mul_assoc (M*N) M N,h.right,p.square]

theorem Z_mul_C (h : Pure Q R M N) (r : Support R) : Z P Q * C M N = Z P R := by
  have a : Q.trace = R.trace := by rw [← h.right,← h.left,Matrix.trace_mul_comm]
  have e : N*Q*M = R := by
    rw [← h.right,← Matrix.mul_assoc N M N,Matrix.mul_assoc (N*M) N M,h.left,r.square]
  rw [Z_mul_C_explicit P Q R M N a,e]
  rfl

end Holant.ClassicalSum.Cycle.Transition
