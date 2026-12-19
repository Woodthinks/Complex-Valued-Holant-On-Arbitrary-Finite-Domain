import Holant.SharedJoint
import Holant.TorusDiagonal

/-! A unitary commuting with a diagonalizable Hermitian family
can be included while keeping that family diagonal. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Gauge Channel.Corners Channel.Mixing Interpolation Matrix Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {S : Set (Op I)}
    {U : Rot I} {p : I → ℂ} {x : I → ℝ}


theorem unitary_joint {J : Type} (A : J → Op I) (ha : ∀ j, (A j).IsHermitian)
    (hc : ∀ j k, Commute (A j) (A k)) (M : Op I) (hu : Mᴴ * M = 1)
    (hm : ∀ j, Commute M (A j)) :
    ∃ (U : Rot I) (p : I → ℂ), rotateDiagonal U p = M ∧
      (∀ i, star (p i) * p i = 1) ∧ (∀ j, ∃ x, realRotate U x = A j) := by
  let H := M + Mᴴ
  let K := Complex.I • (M - Mᴴ)
  have hH : H.IsHermitian := by simp [H,Matrix.IsHermitian,add_comm]
  have hK : K.IsHermitian := by
    simp only [K,Matrix.IsHermitian,conjTranspose_smul,conjTranspose_sub,
      conjTranspose_conjTranspose,Complex.star_def,Complex.conj_I,neg_smul,
      ← smul_neg,neg_sub]
  have hstar (j : J) : Commute Mᴴ (A j) := by
    have he := congrArg Matrix.conjTranspose (hm j).eq
    rw [conjTranspose_mul,conjTranspose_mul,(ha j).eq] at he
    exact he.symm
  have hr : Commute M Mᴴ := ((mul_eq_one_comm.mp hu).trans hu.symm)
  have hHj (j : J) : Commute H (A j) := (hm j).add_left (hstar j)
  have hKj (j : J) : Commute K (A j) := ((hm j).sub_left (hstar j)).smul_left _
  have hHK : Commute H K := (((Commute.refl M).sub_right hr).add_left
    (hr.symm.sub_right (Commute.refl _))).smul_right _
  let T : J ⊕ Bool → Op I := Sum.elim A (fun b => if b then H else K)
  have ht : ∀ j, (T j).IsHermitian := by
    rintro (j|(_|_))
    · exact ha _
    · exact hK
    · exact hH
  have htc : ∀ j k, Commute (T j) (T k) := by
    rintro (j|(_|_)) (k|(_|_))
    · exact hc j k
    · exact (hKj j).symm
    · exact (hHj j).symm
    · exact hKj k
    · exact Commute.refl _
    · exact hHK.symm
    · exact hHj k
    · exact hHK
    · exact Commute.refl _
  obtain ⟨U,r,h⟩ := joint T ht htc
  let z (b : Bool) : I → ℂ := fun i => (r (.inr b) i : ℂ)
  let p := (2 : ℂ)⁻¹ • (z true - Complex.I • z false)
  have hp : rotateDiagonal U p = M := by
    have h1 : rotateDiagonal U (z true) = H := h (.inr true)
    have h2 : rotateDiagonal U (z false) = K := h (.inr false)
    unfold p
    rw [rotateDiagonal_smul,rotateDiagonal_sub,rotateDiagonal_smul,h1,h2]
    unfold H K
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,
      add_assoc,add_sub_left_comm,sub_self,add_zero,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
  refine ⟨U,p,hp,?_,fun j => ⟨_,h (.inl j)⟩⟩
  rw [← hp,rotateDiagonal_star,rotateDiagonal_mul,← rotateDiagonal_one U] at hu
  exact fun i => congrFun (rotateDiagonal_injective U hu) i

end Holant.Six
