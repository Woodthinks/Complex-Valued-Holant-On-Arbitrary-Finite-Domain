import Holant.ChannelChoiLoop

/-!
# Restriction of a directed wire to an isometric image

The second factor of a Choi space is a conjugate space. Reversing its
wire therefore conjugates the inclusion. Tracing out an isometrically
included wire gives the same answer on the surviving factors.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped Kronecker

variable {X Y Z L K : Type} [Fintype Z] [Fintype L]

theorem expand_choi [Fintype K] (A : Matrix X Z ℂ) (B : Matrix Y L ℂ) (W : K → Matrix Z L ℂ) :
    expand (A ⊗ₖ (Bᴴ)ᵀ) (choi W) = choi (embed A B W) := by
  let H : Matrix (Z × L) K ℂ := Matrix.of fun p k => W k p.1 p.2
  let G : Matrix (X × Y) K ℂ := Matrix.of fun p k => embed A B W k p.1 p.2
  let J := A ⊗ₖ (Bᴴ)ᵀ
  have h : J * H = G := by
    ext ⟨i,j⟩ k
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
    simp only [J,G,H,Matrix.of_apply,embed,Matrix.kronecker_apply,Matrix.transpose_apply,
      Matrix.mul_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change J * (H * Hᴴ) * Jᴴ = G * Gᴴ
  rw [← h,Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

omit [Fintype Z] [Fintype L] in
private theorem unit_pair [DecidableEq Z] [DecidableEq L] (p q : Z × L) (z : ℂ) :
    Matrix.single p q z = Matrix.single p.1 q.1 z ⊗ₖ Matrix.single p.2 q.2 1 := by
  rw [Matrix.single_kronecker_single,mul_one]

theorem left_expand [Fintype Y] [DecidableEq L] (A : Matrix X Z ℂ) {B : Matrix Y L ℂ}
    (h : Bᴴ * B = 1) (M : Op (Z × L)) :
    left (expand (A ⊗ₖ B) M) = expand A (left M) := by
  classical
  rw [Matrix.matrix_eq_sum_single M]
  simp only [expand_sum,left_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [unit_pair,expand_pair,left_tensor,left_tensor,expand_trace h,expand_scalar]

namespace Register

omit [Fintype Z] [Fintype L] in
theorem reverse_sum [Fintype K] (f : K → Op (Z × L)) :
    reverseLast (∑ k, f k) = ∑ k, reverseLast (f k) := by
  ext i j
  simp only [reverseLast,Matrix.of_apply,Matrix.sum_apply]

omit [Fintype Z] in
theorem transpose_expand (B : Matrix Y L ℂ) (M : Op L) :
    (expand B M)ᵀ = expand (Bᴴ)ᵀ Mᵀ := by
  simp only [expand,Matrix.transpose_mul,Matrix.mul_assoc]
  congr 2
  ext i j
  simp

theorem reverse_expand (A : Matrix X Z ℂ) (B : Matrix Y L ℂ) (M : Op (Z × L)) :
    reverseLast (expand (A ⊗ₖ B) M) = expand (A ⊗ₖ (Bᴴ)ᵀ) (reverseLast M) := by
  classical
  rw [Matrix.matrix_eq_sum_single M]
  simp only [expand_sum,reverse_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [unit_pair,expand_pair,reverse_pair,reverse_pair,expand_pair,transpose_expand]

end Register

end Holant.Channel
