import Holant.FourPortRankCriterion
import Holant.PackedIncidence

/-! Invertible paired changes on the physical incidences preserve
the three raw ranks of a four-port tensor. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel
open Matrix Channel.Filtration
open Channel.Filtration.Packed
open scoped Kronecker Classical ComplexOrder MatrixOrder

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

private def firstRest : D × D × D ≃ Rest (false,false) D where
  toFun t q := Cover.args (Classical.choice ‹Nonempty D›) t.1 t.2.1 t.2.2 q.val
  invFun f := (f ⟨(false,true),by decide⟩, f ⟨(true,false),by decide⟩, f ⟨(true,true),by decide⟩)
  left_inv _ := rfl
  right_inv f := by
    funext j
    rcases j with ⟨⟨_|_,_|_⟩,h⟩
    · exact (h rfl).elim
    all_goals rfl

private def secondRest : D × D × D ≃ Rest (false,true) D where
  toFun t q := Cover.args t.1 (Classical.choice ‹Nonempty D›) t.2.1 t.2.2 q.val
  invFun f := (f ⟨(false,false),by decide⟩, f ⟨(true,false),by decide⟩, f ⟨(true,true),by decide⟩)
  left_inv _ := rfl
  right_inv f := by
    funext j
    rcases j with ⟨⟨_|_,_|_⟩,h⟩
    · rfl
    · exact (h rfl).elim
    all_goals rfl

omit [DecidableEq D] in
private theorem first_rank (T : Four D) :
    (splitJoint T).rank = (Packed.flatten (false,false) T).rank := by
  have h : Holant.Channel.flatten (Marginal.split T) =
      ((Packed.flatten (false,false) T)ᵀ).submatrix firstRest (Equiv.refl D) := by
    ext ⟨a,b,c⟩ i
    apply congrArg T
    funext q
    rcases q with ⟨_|_,_|_⟩ <;> rfl
  rw [splitJoint, choi_flatten, Matrix.rank_self_mul_conjTranspose, h,
    Matrix.rank_submatrix, Matrix.rank_transpose]

omit [DecidableEq D] in
private theorem second_rank (T : Four D) :
    (left (splitJoint T)).rank = (Packed.flatten (false,true) T).rank := by
  have h : secondFlat T =
      ((Packed.flatten (false,true) T)ᵀ).submatrix secondRest (Equiv.refl D) := by
    ext ⟨a,b,c⟩ i
    apply congrArg T
    funext q
    rcases q with ⟨_|_,_|_⟩ <;> rfl
  rw [rank_secondFlat, h, Matrix.rank_submatrix, Matrix.rank_transpose]

omit [Fintype D] [DecidableEq D] [Nonempty D] in
private def loops : ((D × D) × (D × D)) ≃ (Port → D) where
  toFun p := Cover.args p.1.1 p.1.2 p.2.2 p.2.1
  invFun x := ((x (false,false), x (false,true)), (x (true,true), x (true,false)))
  left_inv _ := rfl
  right_inv _ := funext fun ⟨a,b⟩ => by cases a <;> cases b <;> rfl

omit [Nonempty D] in
private theorem diagramMatrix_act (g : Physical.Group ℂ Bool D) (T : Four D) :
    diagramMatrix (act g T) =
      (endMatrix g (false,false) ⊗ₖ endMatrix g (false,true)) * diagramMatrix T *
        (endMatrix g (true,true) ⊗ₖ endMatrix g (true,false))ᵀ := by
  ext r s
  change act g T (loops (r,s)) = _
  rw [act, ← loops.sum_comp, Fintype.sum_prod_type]
  simp only [kernel, Fintype.prod_prod_type, Fintype.prod_bool, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.kroneckerMap_apply, diagramMatrix, Matrix.of_apply, endMatrix,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rcases r with ⟨r₁,r₂⟩
    rcases s with ⟨s₁,s₂⟩
    rcases i with ⟨i₁,i₂⟩
    rcases j with ⟨j₁,j₂⟩
    change Fiber.entry (g true) true s₁ i₁ * Fiber.entry (g true) false s₂ i₂ *
        (Fiber.entry (g false) true r₂ j₂ * Fiber.entry (g false) false r₁ j₁) *
          T (Cover.args j₁ j₂ i₂ i₁) = _
    ring

omit [Nonempty D] in
private theorem diagram_rank (g : Physical.Group ℂ Bool D) (T : Four D) :
    (diagramMatrix (act g T)).rank = (diagramMatrix T).rank := by
  have le (u : Physical.Group ℂ Bool D) (V : Four D) :
      (diagramMatrix (act u V)).rank ≤ (diagramMatrix V).rank := by
    rw [diagramMatrix_act]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact (le g T).antisymm (by simpa only [← act_mul, inv_mul_cancel, act_one] using le g⁻¹ (act g T))

theorem fourPortRanks_act (g : Physical.Group ℂ Bool D) (T : Four D) :
    fourPortRanks (act g T) = fourPortRanks T := by
  simp only [fourPortRanks, first_rank, second_rank, flatten_rank_act, diagram_rank]

end Holant.Channel
