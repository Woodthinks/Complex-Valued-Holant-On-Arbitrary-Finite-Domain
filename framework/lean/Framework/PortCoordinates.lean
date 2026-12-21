import Framework.ColumnSpan

/-! Coordinate retractions on a subspace of a state space. No choice of an orthogonal complement is required for a degenerate bilinear restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1140000
noncomputable section
namespace Holant.Framework.PortSpan
open Matrix Module

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]

theorem basis (W : Submodule ℂ (D → ℂ)) :
    ∃ (X : Matrix D (Fin (finrank ℂ W)) ℂ) (P : Matrix (Fin (finrank ℂ W)) D ℂ),
      P*X=1 ∧ LinearMap.range X.mulVecLin=W ∧ ∀ x ∈ W, X *ᵥ (P *ᵥ x)=x := by
  let e := (Module.finBasis ℂ W).equivFun
  obtain ⟨p,h⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let A := W.subtype ∘ₗ e.symm.toLinearMap
  let B := e.toLinearMap ∘ₗ p
  refine ⟨LinearMap.toMatrix' A,LinearMap.toMatrix' B,?_,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    apply LinearMap.ext
    intro x
    change e (p ↑(e.symm x))=x
    rw [show p ↑(e.symm x)=e.symm x from LinearMap.congr_fun h (e.symm x),
      LinearEquiv.apply_symm_apply]
  · change LinearMap.range (Matrix.toLin' (LinearMap.toMatrix' A))=W
    rw [Matrix.toLin'_toMatrix']
    unfold A
    rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]
  intro x k
  rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  change ↑(e.symm (e (p x)))=x
  rw [LinearEquiv.symm_apply_apply,show p x=⟨x,k⟩ from LinearMap.congr_fun h ⟨x,k⟩]

omit [DecidableEq D] [DecidableEq L] in
theorem radical (X : Matrix D L ℂ) {R : Type} [Fintype R]
    (Y : Matrix L R ℂ) (P : Matrix R L ℂ) [DecidableEq R]
    (s : Y*Yᵀ=Xᵀ*X) (h : P*Y=1) (x : L → ℂ) :
    Yᵀ *ᵥ x=0 ↔ Xᵀ *ᵥ (X *ᵥ x)=0 := by
  rw [Matrix.mulVec_mulVec,← s,← Matrix.mulVec_mulVec]
  refine ⟨fun a => by rw [a,mulVec_zero],fun a => ?_⟩
  have t := congrArg (P *ᵥ ·) a
  rwa [Matrix.mulVec_mulVec,h,one_mulVec,mulVec_zero] at t

end Holant.Framework.PortSpan
