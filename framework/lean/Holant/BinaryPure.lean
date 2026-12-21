import Holant.BinaryFactors

/-! A tensor with one trivial boundary bundle satisfies the ordinary
marginal identity. When the first bundle is trivial the two marginals
act identically on the remaining pure bipartite tensor. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.BinaryFactors
open Marginal

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (t : Marginal.Tensor X Y Z)

private theorem pure_left [Unique X] (y : Y) (z : Z) :
    (∑ i, first t y i * t default i z) = ∑ j, second t z j * t default y j := by
  simp only [first,second,joint,Fintype.sum_unique,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private theorem pure_right [Unique X] (v : Y) (w : Z) :
    (∑ j, star (t default v j) * second t j w) = ∑ i, star (t default i w) * first t i v := by
  simp only [first,second,joint,Fintype.sum_unique,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem pure [Unique X] : Pass t := by
  intro y z v w
  calc
    lhs t y z v w = (∑ i, first t y i * t default i z) *
        (∑ j, star (t default v j) * second t j w) := by
      simp only [lhs,joint,Fintype.sum_unique,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ = (∑ j, second t z j * t default y j) *
        (∑ i, star (t default i w) * first t i v) := by rw [pure_left,pure_right]
    _ = rhs t y z v w := by
      rw [mul_comm,Finset.sum_mul]
      simp only [rhs,joint,Fintype.sum_unique,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pass_missing (h : Subsingleton X ∨ Subsingleton Y ∨ Subsingleton Z) : Marginal.Pass t := by
  rcases h with hX | hY | hZ
  · rcases isEmpty_or_nonempty X with h | h
    · exact pass_of_diagonal t (by intro y z v w _; simp [joint])
    · let _ : Unique X := ⟨⟨Classical.choice h⟩,fun _ => Subsingleton.elim _ _⟩
      exact pure t
  · intro y z v w
    let _ : Unique Y := ⟨⟨y⟩,fun _ => Subsingleton.elim _ _⟩
    have he (i j) : second t i j = joint t y i y j := by
      unfold second
      rw [Fintype.sum_unique]
      rfl
    rw [Subsingleton.elim v y]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Subsingleton.elim i y,he,he]
    ring
  · intro y z v w
    let _ : Unique Z := ⟨⟨z⟩,fun _ => Subsingleton.elim _ _⟩
    have he (i j) : first t i j = joint t i z j z := by
      unfold first
      rw [Fintype.sum_unique]
      rfl
    rw [Subsingleton.elim w z]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Subsingleton.elim j z,he,he]
    ring

end Holant.BinaryFactors
