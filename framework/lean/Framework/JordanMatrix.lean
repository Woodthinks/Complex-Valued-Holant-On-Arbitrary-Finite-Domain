import Framework.NilpotentBasis

/-! A finite complex nilpotent matrix is similar to the shift of a concrete family of chains. The two change-of-basis matrices are supplied with both inverse identities. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Module
variable {L D : Type} [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]

omit [DecidableEq L] [Fintype L] in
theorem coordinates (b : Basis D ℂ (L → ℂ)) (i : L) (x : D) :
    LinearMap.toMatrix' b.equivFun.symm.toLinearMap i x=b x i := by
  rw [LinearMap.toMatrix'_apply,LinearEquiv.coe_coe]
  have u : Pi.single x (1 : ℂ)=b.equivFun (b x) := by
    funext j
    simp [Pi.single_apply,Basis.equivFun_self,eq_comm]
  rw [u,LinearEquiv.symm_apply_apply]

theorem similar (A : Matrix L L ℂ) (J : Chains D) (b : Basis D ℂ (L → ℂ))
    (h : Aligned A.toLin' J b) :
    ∃ (U : Matrix L D ℂ) (R : Matrix D L ℂ),
      U*R=1 ∧ R*U=1 ∧ A*U=U*shift J := by
  refine ⟨LinearMap.toMatrix' b.equivFun.symm.toLinearMap,LinearMap.toMatrix' b.equivFun.toLinearMap,
    ?_,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    exact LinearMap.ext fun x => b.equivFun.symm_apply_apply x
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    exact LinearMap.ext fun x => b.equivFun.apply_symm_apply x
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [coordinates]
  have k := congrFun (h j) i
  rw [Matrix.toLin'_apply,Matrix.mulVec,dotProduct] at k
  rw [k]
  by_cases t : J.a j < J.w j <;> simp [column,t]

theorem chains (A : Matrix L L ℂ) (z : IsNilpotent A) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (J : Chains D)
      (U : Matrix L D ℂ) (R : Matrix D L ℂ), U*R=1 ∧ R*U=1 ∧ A*U=U*shift J := by
  classical
  obtain ⟨D,d,J,b,h⟩ := basis A.toLin' (z.map Matrix.toLinAlgEquiv')
  exact ⟨D,d,inferInstance,J,similar A J b h⟩

end Holant.Framework.Sliding
