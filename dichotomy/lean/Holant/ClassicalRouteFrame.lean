import Holant.ClassicalRoutePairing

/-!
# Coordinate transport for prefix maps

A pair of inverse matrices acts on a matrix algebra by conjugation.
Two independent coordinate changes, one at each end, preserve the
trace pairing. A closed route also preserves every moment of its
partial trace.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Transition

variable {X K : Type} [Field K] [Fintype X] [DecidableEq X]

structure Coordinates (X K : Type) [Field K] [Fintype X] [DecidableEq X] where
  U : Matrix X X K
  V : Matrix X X K
  uv : U * V = 1
  vu : V * U = 1

namespace Coordinates

variable (a b c : Coordinates X K) (T R : MapOn X K)

def direct := C a.U a.V
def inverse := C a.V a.U

omit [Fintype X] in
theorem C_ident : C (1 : Matrix X X K) 1 = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : i = k <;> simp [C,conjugation,Matrix.one_apply,h,eq_comm (a := l)]

theorem direct_inverse : a.direct * a.inverse = 1 := by
  rw [direct,inverse,C_mul_C,a.uv,C_ident]

theorem inverse_direct : a.inverse * a.direct = 1 := by
  rw [direct,inverse,C_mul_C,a.vu,C_ident]

def reframe := a.direct * T * b.inverse

theorem cancel : a.inverse * a.reframe b T * b.direct = T := by
  rw [reframe,← Matrix.mul_assoc,← Matrix.mul_assoc,a.inverse_direct,Matrix.one_mul,
    Matrix.mul_assoc,b.inverse_direct,Matrix.mul_one]

theorem injective : Function.Injective (a.reframe b) := by
  intro M N h
  rw [← a.cancel b M,h,a.cancel]

theorem multiply : a.reframe b T * b.reframe c R = a.reframe c (T * R) := by
  rw [reframe,reframe,reframe,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ b.inverse,
    b.inverse_direct,Matrix.mul_one,Matrix.mul_assoc _ T R]

theorem reverse : backwards (a.reframe b T) = b.reframe a (backwards T) := by
  rw [reframe,reframe,backwards_mul,backwards_mul, direct,direct,inverse,inverse,
    backwards_conjugation,backwards_conjugation,Matrix.mul_assoc]

theorem trace_change : trace (a.reframe a T) = trace T := by
  rw [reframe,Matrix.trace_mul_comm,← Matrix.mul_assoc,a.inverse_direct,Matrix.one_mul]

theorem invariant : pairing (a.reframe b T) (a.reframe b R) = pairing T R := by
  rw [pairing,pairing,reverse,multiply,trace_change]

theorem partial_trace : partialTrace (a.reframe a T) = a.Vᵀ * partialTrace T * a.Uᵀ := by
  have he (x y i : X) :
      a.reframe a T (i,x) (i,y) =
        ∑ m, ∑ n, ∑ k, ∑ l, a.V m x * T (k,m) (l,n) * a.U y n * (a.V l i * a.U i k) := by
    simp only [reframe,direct,inverse,C,conjugation,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    -- Rearrange the four summation indices.
    conv_lhs =>
      enter [2,n,2,l]
      rw [Finset.sum_comm]
    conv_lhs =>
      enter [2,n]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext x y
  rw [partialTrace,Matrix.of_apply]
  simp only [he]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,partialTrace,Matrix.of_apply,
    Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have hc (l : X) : (∑ i, a.V l i * a.U i k) = if l = k then 1 else 0 := by
    rw [← Matrix.mul_apply,a.vu,Matrix.one_apply]
  simp only [← Finset.mul_sum,hc]
  simp

theorem partial_power (m : ℕ) :
    partialTrace (a.reframe a T) ^ m = a.Vᵀ * (partialTrace T ^ m) * a.Uᵀ := by
  rw [partial_trace]
  induction m with
  | zero => rw [pow_zero,pow_zero,Matrix.mul_one,← Matrix.transpose_mul,a.uv,Matrix.transpose_one]
  | succ m ih =>
    rw [pow_succ,ih,pow_succ,Matrix.mul_assoc _ a.Uᵀ,
      ← Matrix.mul_assoc a.Uᵀ,← Matrix.mul_assoc a.Uᵀ,← Matrix.transpose_mul,a.vu,
      Matrix.transpose_one,Matrix.one_mul]
    simp only [Matrix.mul_assoc]

theorem moment (m : ℕ) : gate m (a.reframe a T) = gate m T := by
  rw [gate,gate,partial_power,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    ← Matrix.transpose_mul,a.vu,Matrix.transpose_one,Matrix.one_mul]

end Coordinates

end Route

end Holant.Pauli

