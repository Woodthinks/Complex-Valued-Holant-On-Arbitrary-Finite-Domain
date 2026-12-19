import Holant.MachineScanImages
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Nondegenerate pairings determine the two transposed image
projections used to start the support scan. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Images
open Matrix

variable {A B C K : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]

omit [Fintype A] in
private theorem mul_range_le (M : Matrix A B K) (N : Matrix B C K) :
    (M * N).mulVecLin.range ≤ M.mulVecLin.range := by
  rw [Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

omit [Fintype A] in
private theorem col_mem (M : Matrix A B K) (j : B) : M.col j ∈ M.mulVecLin.range := by
  classical
  exact ⟨Pi.single j 1, Matrix.mulVec_single_one _ _⟩

theorem vecMul_zero_iff (M : Matrix A B K) (v : A → K) :
    v ᵥ* M = 0 ↔ ∀ w ∈ M.mulVecLin.range, v ⬝ᵥ w = 0 := by
  constructor
  · rintro h _ ⟨z,rfl⟩
    change v ⬝ᵥ (M *ᵥ z) = 0
    rw [Matrix.dotProduct_mulVec, h, zero_dotProduct]
  · intro h
    funext j
    exact h (M.col j) (col_mem M j)

omit [Fintype A] in
private theorem mul_of_range_le {M : Matrix A B K} {N : Matrix A C K}
    (h : N.mulVecLin.range ≤ M.mulVecLin.range) : ∃ V : Matrix B C K, M * V = N := by
  choose z hz using fun j => h (col_mem N j)
  refine ⟨Matrix.of fun i j => z j i, Matrix.ext fun i j => ?_⟩
  exact congrFun (hz j) i

theorem Range.congr_image {F : Matrix A B K} {G : Matrix A C K} {P : Matrix A A K}
    (h : Range F P) (e : F.mulVecLin.range = G.mulVecLin.range) : Range G P := by
  obtain ⟨U, hu⟩ := mul_of_range_le e.ge
  obtain ⟨V, hv⟩ := mul_of_range_le e.le
  obtain ⟨W, hw⟩ := h.spans
  refine ⟨?_, ⟨V * W, ?_⟩⟩
  · rw [← hu, ← Matrix.mul_assoc, h.acts]
  · rw [← Matrix.mul_assoc, hv, hw]

omit [Fintype C] in
private theorem rank_overlap (F : Matrix A B K) (G : Matrix A C K)
    (h : ∀ v ∈ F.mulVecLin.range, v ᵥ* G = 0 → v = 0) : (Gᵀ * F).rank = F.rank := by
  let T : F.mulVecLin.range →ₗ[K] (C → K) := Gᵀ.mulVecLin.comp F.mulVecLin.range.subtype
  have hin : Function.Injective T := (LinearMap.ker_eq_bot.mp (by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply Subtype.ext
    apply h _ v.property
    change Gᵀ *ᵥ v.val = 0 at hv
    rwa [Matrix.mulVec_transpose] at hv))
  have hr : T.range = Submodule.map Gᵀ.mulVecLin F.mulVecLin.range := by
    dsimp only [T]
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp, ← hr,
    LinearMap.finrank_range_of_inj hin]

/-- The projections at two paired ends are transposes of one another
when the respective image spaces have zero radicals. -/
theorem range_of_nondegenerate (F : Matrix A B K) (G : Matrix A C K)
    (h : ∀ v ∈ F.mulVecLin.range, v ᵥ* G = 0 → v = 0)
    (k : ∀ v ∈ G.mulVecLin.range, v ᵥ* F = 0 → v = 0) :
    ∃ P, Range F P ∧ Range G Pᵀ := by
  classical
  have rF := rank_overlap F G h
  have rG : (Gᵀ * F).rank = G.rank := by
    rw [← Matrix.rank_transpose (Gᵀ * F), Matrix.transpose_mul, Matrix.transpose_transpose]
    exact rank_overlap G F k
  have hRange : (Gᵀ * F).mulVecLin.range = Gᵀ.mulVecLin.range := by
    refine Submodule.eq_of_le_of_finrank_le (mul_range_le _ _) ?_
    change Gᵀ.rank ≤ (Gᵀ * F).rank
    rw [Matrix.rank_transpose, rG]
  obtain ⟨V,hV⟩ := mul_of_range_le hRange.ge
  let P := F * V
  have hG : Gᵀ * P = Gᵀ := by rwa [← Matrix.mul_assoc]
  have hGt : Pᵀ * G = G := by
    have he := congrArg Matrix.transpose hG
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using he
  have hF : P * F = F := by
    have hzero : Gᵀ * (P * F - F) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hG, sub_self]
    have hsub : (P * F).mulVecLin.range ≤ F.mulVecLin.range := by
      change ((F * V) * F).mulVecLin.range ≤ _
      rw [Matrix.mul_assoc]
      exact mul_range_le _ _
    apply sub_eq_zero.mp
    ext i j
    have hj : (P * F - F).col j ∈ F.mulVecLin.range :=
      Submodule.sub_mem _ (hsub (col_mem _ _)) (col_mem _ _)
    have hk : (P * F - F).col j ᵥ* G = 0 := by
      rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hzero,
        Matrix.zero_mulVec]
    exact congrFun (h _ hj hk) i
  have e : G.mulVecLin.range = Pᵀ.mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [← hGt]
      exact mul_range_le _ _
    · change Pᵀ.rank ≤ G.rank
      rw [Matrix.rank_transpose, ← rG, rF]
      exact Matrix.rank_mul_le_left _ _
  exact ⟨P, ⟨hF, ⟨V,rfl⟩⟩, ⟨hGt, mul_of_range_le e.ge⟩⟩

end Holant.Oracle.Chart.Images
