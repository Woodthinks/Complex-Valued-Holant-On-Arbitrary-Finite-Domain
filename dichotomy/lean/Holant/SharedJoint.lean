import Holant.SharedLog
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! A common unitary frame for any commuting family, including infinite families. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Module Gauge Corners Mixing
open scoped MatrixOrder ComplexOrder Classical
variable {ι X : Type} [Fintype X] [DecidableEq X]

set_option maxHeartbeats 800000 in
theorem joint (A : ι → Op X) (h : ∀ i, (A i).IsHermitian)
    (hc : ∀ i j, Commute (A i) (A j)) :
    ∃ (U : Rot X) (r : ι → X → ℝ), ∀ i, realRotate U (r i) = A i := by
  let E := EuclideanSpace ℂ X
  let T : ι → End ℂ E := fun i => toEuclideanLin (A i)
  have ht : ∀ i, (T i).IsSymmetric := fun i => isSymmetric_toEuclideanLin_iff.mpr (h i)
  have hp : Pairwise (Function.onFun Commute T) := by
    intro i j _
    change toLpLin 2 2 (A i) ∘ₗ toLpLin 2 2 (A j) = toLpLin 2 2 (A j) ∘ₗ toLpLin 2 2 (A i)
    rw [← toLpLin_mul, ← toLpLin_mul, (hc i j).eq]
  let V : (ι → ℂ) → Submodule ℂ E := fun χ => ⨅ i, End.eigenspace (T i) (χ i)
  have hv : ⨆ χ, V χ = ⊤ := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ht hp
  have hfin : IsCompactElement (⊤ : Submodule ℂ E) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  obtain ⟨s,hs⟩ := hfin.exists_finset_of_le_iSup V hv.ge
  have ho := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ht).comp
    (Subtype.val_injective (p := fun χ => χ ∈ s))
  have hi : DirectSum.IsInternal (fun χ : s => V χ) := by
    apply ho.isInternal_iff.mpr
    have he : (⨆ χ : s, V χ) = ⊤ := by rw [iSup_subtype]; exact top_unique hs
    rw [he,Submodule.top_orthogonal_eq_bot]
  have hd : finrank ℂ E = Fintype.card X := finrank_euclideanSpace
  let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin _)
  let B := (DirectSum.IsInternal.subordinateOrthonormalBasis hd hi ho).reindex e
  let vals : X → ι → ℂ := fun j =>
    (DirectSum.IsInternal.subordinateOrthonormalBasisIndex hd hi (e.symm j) ho).val
  have hb : ∀ i j, B j ∈ End.eigenspace (T i) (vals j i) := by
    intro i j
    apply (iInf_le (fun i => End.eigenspace (T i) (vals j i)) i : V (vals j) ≤ _)
    unfold B
    rw [OrthonormalBasis.reindex_apply]
    exact DirectSum.IsInternal.subordinateOrthonormalBasis_subordinate hd hi (e.symm j) ho
  let U : Rot X :=
    ⟨(EuclideanSpace.basisFun X ℂ).toBasis.toMatrix B.toBasis,
      (EuclideanSpace.basisFun X ℂ).toMatrix_orthonormalBasis_mem_unitary B⟩
  refine ⟨U,fun i j => (vals j i).re,fun i => ?_⟩
  have hu : A i * U.val = U.val * diagonal (fun j => ((vals j i).re : ℂ)) := by
    ext k j
    have hn : B j ≠ 0 := B.toBasis.ne_zero j
    have hvv : End.HasEigenvalue (T i) (vals j i) :=
      fun he => hn ((Submodule.mem_bot ℂ).mp (he ▸ hb i j))
    rw [Matrix.mul_diagonal, Complex.conj_eq_iff_re.mp ((ht i).conj_eigenvalue_eq_self hvv),
      mul_comm]
    have hj := End.mem_eigenspace_iff.mp (hb i j)
    exact congrArg (fun z : E => z k) hj
  change U.val * diagonal _ * U.valᴴ = _
  rw [← hu, Matrix.mul_assoc, unitary_right U, Matrix.mul_one]

end Holant.Channel
