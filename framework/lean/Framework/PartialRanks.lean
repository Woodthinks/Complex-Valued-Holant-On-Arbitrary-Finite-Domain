import Framework.JordanGram

/-! The ranks of a partial inverse pair and of the product of their two projections. These statements use no diagonalization. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix
variable {D : Type} [Fintype D] [DecidableEq D]

theorem ranks {A B : Matrix D D ℂ} (h : A*B*A=A) :
    (A*B).rank=A.rank ∧ (B*A).rank=A.rank ∧ ((B*A)*(A*B)).rank=(A^2).rank := by
  have q : A*(B*A)=A := by rw [← Matrix.mul_assoc,h]
  refine ⟨le_antisymm (Matrix.rank_mul_le_left _ _) ?_,le_antisymm (Matrix.rank_mul_le_right _ _) ?_,?_⟩
  · simpa only [h] using Matrix.rank_mul_le_left (A*B) A
  · simpa only [q] using Matrix.rank_mul_le_right A (B*A)
  apply le_antisymm
  · have a : (B*A)*(A*B)=B*(A^2)*B := by simp only [pow_two,Matrix.mul_assoc]
    rw [a]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have a : A*((B*A)*(A*B))*A=A^2 := by
    rw [← Matrix.mul_assoc A (B*A),q,Matrix.mul_assoc A (A*B),h,pow_two]
  rw [← a]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem size (p : D → Prop) [DecidablePred p] :
    (indicator p).rank=(Finset.univ.filter p).card := by
  classical
  unfold indicator
  rw [Matrix.rank_diagonal,Fintype.card_subtype]
  apply congrArg Finset.card
  ext x
  by_cases h : p x <;> simp [h]

theorem intersection (p q : D → Prop) [DecidablePred p] [DecidablePred q] :
    (indicator p * indicator q).rank=(Finset.univ.filter p ∩ Finset.univ.filter q).card := by
  have e : indicator p * indicator q=indicator (fun x => p x ∧ q x) := by
    rw [indicator,indicator,Matrix.diagonal_mul_diagonal,indicator]
    apply congrArg Matrix.diagonal
    funext i
    by_cases h : p i <;> simp [h]
  rw [e,size,Finset.filter_and]

end Holant.Framework.Sliding
