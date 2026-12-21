import Framework.BundleKernel

/-! Faithfulness and well-definedness on projective classes. The permutation and the projective direction on every bundle can be recovered from one projective matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Bundles
open Matrix Structure

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable {σ τ : Equiv.Perm I} {X Y : I → Matrix U U ℂ}

theorem recover [Nontrivial U] (y : ∀ i, IsUnit (Y i))
    {c : ℂ} (hc : c ≠ 0) (h : wire σ X=c • wire τ Y) :
    σ=τ ∧ ∀ i, scalarOrbit (X i)=scalarOrbit (Y i) := by
  have a := congrArg (· * wire τ.symm (back τ Y)) h
  rw [product,Matrix.smul_mul,right τ y] at a
  have st := straight hc a
  have e : σ=τ := by
    ext i
    exact τ.symm.injective ((Equiv.congr_fun st i).trans (τ.symm_apply_apply i).symm)
  subst σ
  rw [st] at a
  refine ⟨rfl,fun i => Eq.symm (scalarOrbit_eq_iff.mpr ?_)⟩
  obtain ⟨b,hb,k⟩ := local_scalar hc a i
  rw [back,Equiv.symm_apply_apply] at k
  have p := congrArg (· * Y i) k
  rw [Matrix.smul_mul,one_mul,mul_assoc,Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
    (y i)),mul_one] at p
  exact ⟨b,hb,p⟩

theorem wreath [Nontrivial U] (y : ∀ i, IsUnit (Y i)) :
    scalarOrbit (wire σ X)=scalarOrbit (wire τ Y) ↔
    σ=τ ∧ ∀ i, scalarOrbit (X i)=scalarOrbit (Y i) := by
  constructor
  · intro e
    obtain ⟨c,h,k⟩ := scalarOrbit_eq_iff.mp e.symm
    exact recover y h k.symm
  rintro ⟨rfl,h⟩
  choose c hc e using fun i => scalarOrbit_eq_iff.mp (h i)
  exact scalarOrbit_eq_iff.mpr ⟨∏ i,c i,Finset.prod_ne_zero_iff.mpr (fun i _ => hc i),
    (scale σ X c).symm.trans (congrArg (wire σ) (funext e))⟩

omit [DecidableEq I] [Fintype U] [DecidableEq U] in
theorem reversal (σ : Equiv.Perm I) (X : I → Matrix U U ℂ) :
    (wire σ X)ᵀ=wire σ.symm (fun i => (X (σ.symm i))ᵀ) := by
  ext x y
  change (∏ i, X i (y i) (x (σ i)))=∏ i, X (σ.symm i) (y (σ.symm i)) (x i)
  rw [← Equiv.prod_comp σ (fun i => X (σ.symm i) (y (σ.symm i)) (x i))]
  simp only [Equiv.symm_apply_apply]

end Holant.Framework.Bundles
