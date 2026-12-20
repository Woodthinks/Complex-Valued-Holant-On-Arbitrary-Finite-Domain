import Holant.ChannelAmbient
import Holant.ChannelPlacement

/-! Equality in the right-rank bound for the old marginal gives
dual coordinates for all the position and spectator indices. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel Mixing
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A]


def spectatorColumns (V : Matrix (X × Y) A ℂ) : Matrix Y (X × A) ℂ :=
  Matrix.of fun y z => V (z.1,y) z.2

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem spectator_columns_rank (V : Matrix (X × Y) A ℂ) (D : Op A) :
    (right (expand V D)).rank ≤ (spectatorColumns V).rank := by
  let C : Matrix (X × A) Y ℂ := Matrix.of fun t y => (D * Vᴴ) t.2 (t.1,y)
  have eq : right (expand V D) = spectatorColumns V * C := by
    unfold Channel.expand
    rw [Matrix.mul_assoc]
    ext a b
    simp only [right,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,spectatorColumns,C]
  rw [eq]
  exact Matrix.rank_mul_le_left _ _

private theorem column_left_inverse {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (B : Matrix I J ℂ) (full : B.rank = Fintype.card J) :
    ∃ T : Matrix J I ℂ,T * B = 1 := by
  obtain ⟨f,hf⟩ := LinearMap.exists_leftInverse_of_injective B.mulVecLin (by
    apply Submodule.finrank_eq_zero.mp
    have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi] at h
    change B.rank + _ = _ at h
    omega)
  refine ⟨LinearMap.toMatrix' f,?_⟩
  apply Matrix.toLin'.injective
  simp only [Matrix.toLin'_apply']
  have h : (LinearMap.toMatrix' f).mulVecLin = f := by
    rw [← Matrix.toLin'_apply']
    exact Matrix.toLin'_toMatrix' f
  rw [Matrix.mulVecLin_mul,h,Matrix.mulVecLin_one,hf]

theorem spectator_columns_inverse (V : Matrix (X × Y) A ℂ) (D : Op A)
    (sat : (right (expand V D)).rank = Fintype.card X * Fintype.card A) :
    ∃ T : Matrix (X × A) Y ℂ,T * spectatorColumns V = 1 := by
  apply column_left_inverse
  have h := spectator_columns_rank V D
  rw [sat,← Fintype.card_prod] at h
  exact (Matrix.rank_le_card_width _).antisymm h

end Holant.Pauli.Change
