import Holant.ClassicalPeriodChoice

/-!
# Invertibility on the occupied support

Each history aggregate is a weighted sum of independent corner
inverses. Its explicit inverse uses reciprocal block weights.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X J : Type} [Fintype X] [Fintype J] {P A B : J → Op X} {z w : J → ℂ}

theorem block_mul (h : Sectors P) (hp : ∀ x, A x * P x = A x)
    (hq : ∀ x, P x * B x = B x) (hr : ∀ x, A x * B x = P x)
    (hz : ∀ x, z x * w x = 1) :
    (∑ x, z x • A x) * (∑ x, w x • B x) = ∑ x, P x := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hz,one_smul,hr]
  intro y _ he
  have hh : A x * B y = 0 := by
    rw [← hp x,← hq y,Matrix.mul_assoc,← Matrix.mul_assoc (P x),h.orth _ _ he.symm,
      Matrix.zero_mul,Matrix.mul_zero]
  rw [Matrix.smul_mul,Matrix.mul_smul,hh,smul_zero,smul_zero]

theorem block_apply (h : Sectors P) (hp : ∀ x, P x * A x = A x)
    (y : J) : P y * (∑ x, z x • A x) = z y • A y := by
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · rw [Matrix.mul_smul,hp]
  intro x _ he
  rw [Matrix.mul_smul,← hp x,← Matrix.mul_assoc,h.orth _ _ he.symm,Matrix.zero_mul,smul_zero]

theorem block_reverse (h : Sectors P) (hp : ∀ x, A x * P x = A x)
    (y : J) : (∑ x, z x • A x) * P y = z y • A y := by
  rw [Matrix.sum_mul,Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · rw [Matrix.smul_mul,hp]
  intro x _ he
  rw [Matrix.smul_mul,← hp x,Matrix.mul_assoc,h.orth _ _ he,Matrix.mul_zero,smul_zero]

theorem weighted_inverse (h : Sectors P) (hp : ∀ x, Pure (P x) (P x) (A x) (B x))
    (hz : ∀ x, z x ≠ 0) :
    Pure (∑ x, P x) (∑ x, P x) (∑ x, z x • A x) (∑ x, (z x)⁻¹ • B x) where
  right := block_mul h (fun x => (hp x).onQ') (fun x => (hp x).onQ) (fun x => (hp x).right)
    (fun x => mul_inv_cancel₀ (hz x))
  left := block_mul h (fun x => (hp x).onP') (fun x => (hp x).onP) (fun x => (hp x).left)
    (fun x => inv_mul_cancel₀ (hz x))
  onP := by
    rw [Matrix.sum_mul]
    exact Finset.sum_congr rfl fun x _ => block_apply h (fun i => (hp i).onP) x
  onQ := by
    rw [Matrix.sum_mul]
    exact Finset.sum_congr rfl fun x _ => block_apply h (fun i => (hp i).onQ) x

end Route

end Holant.Pauli

