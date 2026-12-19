import Holant.SixPolar

/-! Orthogonality between different labels makes the ordinary equation
a sum of independent identities on each classical block. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {X Y I J K : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype K]


theorem sandwich_sum (P M Q : I → Op X)
    (hl : ∀ i j, i ≠ j → P i * M j = 0) (hr : ∀ i j, i ≠ j → M i * Q j = 0) :
    (∑ i, P i) * (∑ i, M i) * (∑ i, Q i) = ∑ i, P i * M i * Q i := by
  have h : (∑ i, P i) * (∑ i, M i) = ∑ i, P i * M i := by
    rw [Matrix.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Matrix.sum_mul,Finset.sum_eq_single i]
    · exact fun j _ hj => hl _ _ hj
    simp
  rw [h,Matrix.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_sum,Finset.sum_eq_single i]
  · intro j _ hj
    rw [Matrix.mul_assoc,hr _ _ (Ne.symm hj),Matrix.mul_zero]
  simp

variable {A : I → Type} [∀ i, Fintype (A i)]
    {L : ∀ i, A i × A i → Op X} {R : ∀ i, A i × A i → Op Y}

def DisjointLegs (L : ∀ i, A i × A i → Op X) : Prop :=
  ∀ i j, i ≠ j → ∀ x y, L i x * L j y = 0

theorem polar_sum (hl : DisjointLegs L) (hr : DisjointLegs R)
    (hp : ∀ i, ProductLaw (L i)) (hq : ∀ i, ProductLaw (R i)) :
    Passes (∑ i, together (L i) (R i)) := by
  rw [passes_iff,left_sum,right_sum,sum_kron,kron_sum]
  rw [sandwich_sum,sandwich_sum]
  · apply sum_congr rfl
    intro i _
    exact (passes_iff _).mp (polar (hp i) (hq i))
  all_goals
    intro i j hij
    simp only [together,left_sum,right_sum,left_tensor,right_tensor,sum_kron,kron_sum,
      Matrix.mul_sum,Matrix.sum_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,hl i j hij,hr i j hij,
      smul_zero,Matrix.zero_kronecker,Matrix.kronecker_zero,sum_const_zero]

end Holant.Six
