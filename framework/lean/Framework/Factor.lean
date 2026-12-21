import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Complex.Basic

/-! Minimal rectangular factorizations with explicit left and right retractions. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Framework.Rank
open Matrix Module
variable {D E L : Type} [Fintype D] [Fintype E] [Fintype L] {K : Type} [Field K]

omit [Fintype D] in
theorem zero_iff (M : Matrix D E K) : M.rank = 0 ↔ M = 0 := by
  classical
  constructor
  · intro e
    have h : M.toLin'.range = ⊥ := Submodule.finrank_eq_zero.mp e
    exact Matrix.toLin'.injective ((LinearMap.range_eq_bot.mp h).trans (map_zero _).symm)
  · rintro rfl
    exact rank_zero

/-- The two coordinate matrices have no redundant column. -/
theorem factor (M : Matrix D E K) :
    ∃ (X : Matrix D (Fin M.rank) K) (Y : Matrix E (Fin M.rank) K)
      (P : Matrix (Fin M.rank) D K) (Q : Matrix (Fin M.rank) E K),
      M = X * Yᵀ ∧ P*X=1 ∧ Q*Y=1 := by
  classical
  let f := M.toLin'
  let e : f.range ≃ₗ[K] (Fin M.rank → K) :=
    (Module.finBasis K f.range).equivFun
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨v,hv⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  let X := LinearMap.toMatrix' (f.range.subtype ∘ₗ e.symm.toLinearMap)
  let Y := LinearMap.toMatrix' (e.toLinearMap ∘ₗ f.rangeRestrict)
  let P := LinearMap.toMatrix' (e.toLinearMap ∘ₗ v)
  let Q := LinearMap.toMatrix' (u ∘ₗ e.symm.toLinearMap)
  refine ⟨X,Yᵀ,P,Qᵀ,?_,?_,?_⟩
  · rw [transpose_transpose]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    change f x = ↑(e.symm (e (f.rangeRestrict x)))
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    apply LinearMap.ext
    intro x
    have he : v ↑(e.symm x) = e.symm x := LinearMap.congr_fun hv (e.symm x)
    change e (v ↑(e.symm x)) = x
    rw [he,LinearEquiv.apply_symm_apply]
  · rw [← transpose_mul,← transpose_one (n := Fin M.rank)]
    apply congrArg Matrix.transpose
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    apply LinearMap.ext
    intro x
    have he : f.rangeRestrict (u (e.symm x)) = e.symm x :=
      LinearMap.congr_fun hu (e.symm x)
    change e (f.rangeRestrict (u (e.symm x))) = x
    rw [he,LinearEquiv.apply_symm_apply]

omit [Fintype D] in
/-- The exact loss of rank at an intermediate state space. -/
theorem loss (A : Matrix D E K) (B : Matrix E L K) :
    (A*B).rank + finrank K (B.mulVecLin.range ⊓ A.mulVecLin.ker :
      Submodule K (E → K)) = B.rank := by
  rw [Matrix.rank,Matrix.mulVecLin_mul,LinearMap.range_comp]
  let S := B.mulVecLin.range
  let f := A.mulVecLin
  have h := (f.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq S (f.comp S.subtype).ker,
    LinearMap.ker_comp,Submodule.map_comap_eq,Submodule.range_subtype] at h
  exact h

omit [Fintype D] in
theorem lower (A : Matrix D E K) (B : Matrix E L K) :
    A.rank + B.rank ≤ Fintype.card E + (A*B).rank := by
  have hl := loss A B
  have he := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at he
  have le := Submodule.finrank_mono
    (inf_le_right : B.mulVecLin.range ⊓ A.mulVecLin.ker ≤ A.mulVecLin.ker)
  change A.rank + _ = _ at he
  omega

theorem gram (M : Matrix D D ℂ) :
    2*M.rank - Fintype.card D ≤ (M*Mᵀ).rank ∧ (M*Mᵀ).rank ≤ M.rank ∧
    2*M.rank - Fintype.card D ≤ (Mᵀ*M).rank ∧ (Mᵀ*M).rank ≤ M.rank := by
  have a := lower M Mᵀ
  have b := lower Mᵀ M
  rw [rank_transpose] at a b
  exact ⟨by omega,rank_mul_le_left _ _,by omega,rank_mul_le_right _ _⟩

end Holant.Framework.Rank
