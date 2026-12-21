import Framework.CosetRows

/-! A marginal with nonzero off-diagonal entry has identical slices. Their row sums are constant along the support. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace Holant.Framework.Translate
open Marginal

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {t : Tensor X Y Z} (h : Homogeneous t)

include h
omit [Fintype Y] in
theorem symmetric_first (a b : Y) : first t a b=first t b a := by
  have l (i j) (s : first t i j ≠ 0) : first t i j=first t j i := by
    simp only [first,joint,same_row h s]
  by_cases s : first t a b=0
  · by_cases z : first t b a=0
    · exact s.trans z.symm
    exact (l _ _ z).symm
  exact l _ _ s

omit [Fintype Z] in
theorem symmetric_second (a b : Z) : second t a b=second t b a := by
  have l (i j) (s : second t i j ≠ 0) : second t i j=second t j i := by
    simp only [second,joint,same_col h s]
  by_cases s : second t a b=0
  · by_cases z : second t b a=0
    · exact s.trans z.symm
    exact (l _ _ z).symm
  exact l _ _ s

theorem marginals (y z v w) (n : joint t y z v w ≠ 0) :
    (∑ i, first t y i)=(∑ i, first t v i) ∧
    (∑ j, second t z j)=(∑ j, second t w j) := by
  obtain ⟨x,a,b⟩ := shared n
  obtain ⟨p,q,r,k,_,e,g,_⟩ := h _ _ _ _ _ _ a b
  constructor
  · exact Fintype.sum_equiv q _ _ fun i => by rw [← e,k.first_eq]
  · exact Fintype.sum_equiv r _ _ fun j => by rw [← g,k.second_eq]

theorem left (y z v w) : lhs t y z v w =
    (∑ i, first t y i) * joint t y z v w * (∑ j, second t w j) := by
  rw [lhs,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [symmetric_second h j w]
  by_cases f : first t y i=0
  · rw [f];simp
  by_cases g : second t w j=0
  · rw [g];simp
  simp only [joint,same_row h f,same_col h g]

theorem right (y z v w) : rhs t y z v w =
    (∑ i, first t v i) * joint t y z v w * (∑ j, second t z j) := by
  rw [rhs,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,symmetric_first h i v]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases f : first t v i=0
  · rw [f];simp
  by_cases g : second t z j=0
  · rw [g];simp
  simp only [joint,same_row h f,same_col h g]
  ring

theorem pass : Pass t := by
  intro y z v w
  rw [left h,right h]
  by_cases f : joint t y z v w=0
  · simp [f]
  obtain ⟨a,b⟩ := marginals h _ _ _ _ f
  rw [a,b]

end Holant.Framework.Translate
