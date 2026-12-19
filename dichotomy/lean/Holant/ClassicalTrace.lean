import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# A common power with nonzero traces

Apply Cayley--Hamilton to the tensor product. The trace of the constant
term is nonzero because the matrix is invertible and its dimension is
a unit. This also gives the common-power lemma in positive characteristic.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

namespace Cycle

open Matrix

variable {I X K : Type} [Field K] [Fintype X] [DecidableEq X]

theorem some_trace (M : Matrix X X K) (hm : M.det ≠ 0)
    (hc : (Fintype.card X : K) ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card X ∧ (M ^ m).trace ≠ 0 := by
  by_contra! h
  have hx := M.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range,Matrix.charpoly_natDegree_eq_dim] at hx
  have ht := congrArg Matrix.trace hx
  rw [Matrix.trace_sum,Matrix.trace_zero,Finset.sum_eq_single 0] at ht
  · rw [Matrix.trace_smul,pow_zero,Matrix.trace_one,smul_eq_mul] at ht
    apply hm
    rw [M.det_eq_sign_charpoly_coeff,(mul_eq_zero.mp ht).resolve_right hc,mul_zero]
  · intro i hi hn
    rw [Matrix.trace_smul,h i (Nat.pos_of_ne_zero hn)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),smul_zero]
  simp

variable {D : I → Type} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

def tensor (M : ∀ i, Matrix (D i) (D i) K) : Matrix (∀ i, D i) (∀ i, D i) K :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

variable (M N : ∀ i, Matrix (D i) (D i) K)

omit [∀ i, Fintype (D i)] [DecidableEq I] in
theorem tensor_one : tensor (fun i => (1 : Matrix (D i) (D i) K)) = 1 := by
  ext x y
  simp only [tensor,Matrix.of_apply,Matrix.one_apply,Finset.prod_ite_zero,
    Finset.mem_univ,true_implies,Finset.prod_const_one,funext_iff]

omit [∀ i, DecidableEq (D i)] in
theorem tensor_mul : tensor (fun i => M i * N i) = tensor M * tensor N := by
  ext x y
  simp only [tensor,Matrix.of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

theorem tensor_pow (m : ℕ) : tensor (fun i => M i ^ m) = tensor M ^ m := by
  induction m with
  | zero => simp only [pow_zero,tensor_one]
  | succ n ih => simp only [pow_succ,tensor_mul,ih]

omit [∀ i, DecidableEq (D i)] in
theorem tensor_trace : (tensor M).trace = ∏ i, (M i).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,tensor,Matrix.of_apply]
  rw [Fintype.prod_sum]

theorem common_trace (hi : ∀ i, M i * N i = 1)
    (hc : (↑(∏ i, Fintype.card (D i)) : K) ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ ∏ i, Fintype.card (D i) ∧ ∀ i, (M i ^ m).trace ≠ 0 := by
  have he : tensor M * tensor N = 1 := by rw [← tensor_mul]; simp only [hi,tensor_one]
  have hd : (tensor M).det ≠ 0 := by
    have h := congrArg Matrix.det he
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  obtain ⟨m,hm,hb,ht⟩ := some_trace _ hd (by simpa only [Fintype.card_pi] using hc)
  rw [← tensor_pow,tensor_trace] at ht
  exact ⟨m,hm,by simpa only [Fintype.card_pi] using hb,
    fun i => Finset.prod_ne_zero_iff.mp ht i (Finset.mem_univ i)⟩

end Cycle

end Holant.ClassicalSum

