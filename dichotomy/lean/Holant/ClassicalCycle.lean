import Holant.ClassicalTrace

/-!
# Testing actual cycle traces

For a closed matrix-space prefix, trace the first factor and then
take the trace of a common positive power. On a conjugation by a
matrix W this gives tr(W)^m tr(W^{-m}). The power is chosen from the
inverse matrices. The test thus works even if tr(W⁻¹) vanishes after
reduction. The normalized trace map always passes.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

namespace Cycle

open Matrix

variable {I X Y K : Type} [Field K] [Fintype X] [DecidableEq X]

abbrev MapOn (X K : Type) := Matrix (X × X) (X × X) K

def conjugation (M N : Matrix X X K) : MapOn X K :=
  Matrix.of fun x y => M x.1 y.1 * N y.2 x.2

def normalized (X K : Type) [Field K] [Fintype X] [DecidableEq X] : MapOn X K :=
  Matrix.of fun x y =>
    if x.1 = x.2 ∧ y.1 = y.2 then (Fintype.card X : K)⁻¹ else 0

def partialTrace (A : MapOn X K) : Matrix X X K :=
  Matrix.of fun j l => ∑ i, A (i,j) (i,l)

def gate (m : ℕ) (A : MapOn X K) : K := ((partialTrace A) ^ m).trace

omit [DecidableEq X] in
theorem partial_conjugation (M N : Matrix X X K) :
    partialTrace (conjugation M N) = M.trace • Nᵀ := by
  ext j l
  simp only [partialTrace,conjugation,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.trace,Matrix.diag_apply,Matrix.transpose_apply,Finset.sum_mul]

theorem partial_normalized :
    partialTrace (normalized X K) = (Fintype.card X : K)⁻¹ • (1 : Matrix X X K) := by
  ext j l
  simp [partialTrace,normalized,Matrix.one_apply,ite_and]

theorem gate_conjugation (m : ℕ) (M N : Matrix X X K) :
    gate m (conjugation M N) = M.trace ^ m * (N ^ m).trace := by
  rw [gate,partial_conjugation,smul_pow,Matrix.trace_smul,smul_eq_mul,
    ← Matrix.transpose_pow,Matrix.trace_transpose]

theorem gate_normalized (m : ℕ) :
    gate m (normalized X K) = (Fintype.card X : K)⁻¹ ^ m * (Fintype.card X : K) := by
  rw [gate,partial_normalized,smul_pow,one_pow,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one]

theorem passes (m : ℕ) (hd : (Fintype.card X : K) ≠ 0) :
    gate m (normalized X K) ≠ 0 := by
  rw [gate_normalized]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hd)) hd

variable [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

theorem common_gate (M N : ∀ i, Matrix (D i) (D i) K) (hi : ∀ i, N i * M i = 1)
    (hd : ∀ i, (Fintype.card (D i) : K) ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ ∏ i, Fintype.card (D i) ∧ ∀ i,
      (gate m (conjugation (M i) (N i)) ≠ 0 ↔ (M i).trace ≠ 0) ∧
        gate m (normalized (D i) K) ≠ 0 := by
  obtain ⟨m,hm,hb,ht⟩ := common_trace N M hi
    (by rw [Nat.cast_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  refine ⟨m,hm,hb,fun i => ⟨?_,passes _ (hd i)⟩⟩
  rw [gate_conjugation,mul_ne_zero_iff,and_iff_left (ht i)]
  exact ⟨fun h e => h (by rw [e,zero_pow hm.ne']),pow_ne_zero m⟩

open scoped Kronecker

variable [Fintype Y] [DecidableEq Y]

def alongside (A : MapOn X K) (B : MapOn Y K) : MapOn (X × Y) K :=
  Matrix.of fun i j => A (i.1.1,i.2.1) (j.1.1,j.2.1) * B (i.1.2,i.2.2) (j.1.2,j.2.2)

omit [DecidableEq X] [DecidableEq Y] in
theorem partial_alongside (A : MapOn X K) (B : MapOn Y K) :
    partialTrace (alongside A B) = partialTrace A ⊗ₖ partialTrace B := by
  ext i j
  simp only [partialTrace,alongside,Matrix.of_apply,Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type,Finset.sum_mul_sum]

theorem powers_product (M : Matrix X X K) (N : Matrix Y Y K) (m : ℕ) :
    (M ⊗ₖ N) ^ m = (M ^ m) ⊗ₖ (N ^ m) := by
  induction m with
  | zero => simp only [pow_zero,Matrix.one_kronecker_one]
  | succ k ih => rw [pow_succ,ih,pow_succ,pow_succ,Matrix.mul_kronecker_mul]

theorem gate_product (A : MapOn X K) (B : MapOn Y K) (m : ℕ) :
    gate m (alongside A B) = gate m A * gate m B := by
  rw [gate,partial_alongside,powers_product,Matrix.trace_kronecker]
  rfl

theorem spectator (A : MapOn X K) (m : ℕ) (hy : (Fintype.card Y : K) ≠ 0) :
    gate m (alongside A (normalized Y K)) ≠ 0 ↔ gate m A ≠ 0 := by
  rw [gate_product,mul_ne_zero_iff,and_iff_left (passes _ hy)]

end Cycle

end Holant.ClassicalSum

