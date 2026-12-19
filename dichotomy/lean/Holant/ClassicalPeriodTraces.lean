import Holant.MachineTransitionLaws
import Holant.ClassicalTrace

/-!
# One positive power with nonzero traces on partial supports

Complete the matrix by the identity on its inactive complement.
Applying the trace weighted by the support to Cayley--Hamilton makes
the constant term nonzero. A tensor product gives one multiplier for
all blocks at once.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Pauli

open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition

namespace Route

variable {X J K : Type} [Field K] [Fintype X] [DecidableEq X]
    {P M N : Matrix X X K}

def filled (P M : Matrix X X K) := M + (1-P)

theorem fill_inverse (hp : Support P) (h : Pure P P M N) :
    filled P M * filled P N = 1 := by
  simp only [filled,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,h.right,h.onQ',h.onQ,hp.square]
  abel

theorem fill_positive (hp : Support P) (h : Pure P P M N) {n : ℕ} (hn : 0 < n) :
    P * filled P M ^ n = M ^ n := by
  have he : P * filled P M = M := by
    rw [filled,Matrix.mul_add,h.onP,Matrix.mul_sub,Matrix.mul_one,hp.square,sub_self,add_zero]
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h₀ : n = 0
    · subst n
      simpa only [Nat.zero_add,pow_one] using he
    rw [pow_succ',← Matrix.mul_assoc,he,pow_succ',
      ← ih (Nat.pos_of_ne_zero h₀),← Matrix.mul_assoc,h.onQ']

theorem some_power (hp : Support P) (h : Pure P P M N) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card X ∧ (M ^ k).trace ≠ 0 := by
  have hn := congrArg Matrix.det (fill_inverse hp h)
  rw [Matrix.det_mul,Matrix.det_one] at hn
  by_contra! h0
  have hx := (filled P M).aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range,Matrix.charpoly_natDegree_eq_dim] at hx
  have ht := congrArg (fun A => trace (P * A)) hx
  rw [Matrix.mul_sum,Matrix.mul_zero,Matrix.trace_sum,Matrix.trace_zero,Finset.sum_eq_single 0] at ht
  · rw [Matrix.mul_smul,Matrix.trace_smul,pow_zero,Matrix.mul_one,smul_eq_mul] at ht
    apply left_ne_zero_of_mul_eq_one hn
    rw [Matrix.det_eq_sign_charpoly_coeff,(mul_eq_zero.mp ht).resolve_right hp.unit,mul_zero]
  · intro i hi hi'
    have hg := Nat.pos_of_ne_zero hi'
    rw [Matrix.mul_smul,Matrix.trace_smul,fill_positive hp h hg,
      h0 i hg (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),smul_zero]
  simp

variable [Fintype J] [DecidableEq J]

theorem simultaneous (P M N : J → Matrix X X K)
    (hp : ∀ j, Support (P j)) (h : ∀ j, Pure (P j) (P j) (M j) (N j)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card X ^ Fintype.card J ∧ ∀ j, ((M j)^k).trace ≠ 0 := by
  have ht : Support (tensor P) := by
    constructor
    · rw [← tensor_mul]
      simp only [fun j => (hp j).square]
    rw [tensor_trace]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => (hp j).unit
  have hu : Pure (tensor P) (tensor P) (tensor M) (tensor N) := by
    constructor
    · rw [← tensor_mul]; simp only [fun j => (h j).right]
    · rw [← tensor_mul]; simp only [fun j => (h j).left]
    · rw [← tensor_mul]; simp only [fun j => (h j).onP]
    rw [← tensor_mul]; simp only [fun j => (h j).onQ]
  obtain ⟨k,hk,hb,ht⟩ := some_power ht hu
  rw [← tensor_pow,tensor_trace] at ht
  exact ⟨k,hk,by simpa using hb,fun j => Finset.prod_ne_zero_iff.mp ht j (Finset.mem_univ _)⟩

end Route

end Holant.Pauli

