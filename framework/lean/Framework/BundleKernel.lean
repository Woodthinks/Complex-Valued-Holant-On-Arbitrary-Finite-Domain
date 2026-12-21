import Framework.WirePermutations

/-! A nonzero scalar matrix distinguishes every moved factor in dimension at least two. Fixing all other factors then tests the entire matrix on the remaining factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1080000
noncomputable section
namespace Holant.Framework.Bundles
open Matrix Structure

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable {σ τ : Equiv.Perm I} {X Y : I → Matrix U U ℂ}

variable {c : ℂ}

omit [Fintype U] in
theorem straight [Nontrivial U] (hc : c ≠ 0) (h : wire σ X=c • 1) :
    σ=Equiv.refl I := by
  have nz (x : I → U) (i : I) : X i (x i) (x (σ i)) ≠ 0 := by
    have e : wire σ X x x ≠ 0 := by rw [h,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one];exact hc
    exact Finset.prod_ne_zero_iff.mp e i (Finset.mem_univ _)
  ext i
  change σ i=i
  by_contra k
  obtain ⟨a,b,ab⟩ := exists_pair_ne U
  let y : I → U := fun _ => a
  let x := Function.update y i b
  have q : x ≠ y := fun eq => ab (by simpa [x,y] using congrFun eq.symm i)
  have h0 : wire σ X x y=0 := by rw [h,Matrix.smul_apply,Matrix.one_apply_ne q,smul_zero]
  refine ((Finset.prod_ne_zero_iff (f := fun j => X j (x j) (y (σ j))) (s := Finset.univ)).mpr ?_) h0
  intro j _
  by_cases z : j=i
  · subst j
    have e := nz x i
    rwa [show x (σ i)=y (σ i) from Function.update_of_ne k _ _] at e
  rw [show x j=y j from Function.update_of_ne z _ _]
  exact nz y j

omit [Fintype U] in
theorem local_scalar [Nonempty U] (hc : c ≠ 0)
    (h : wire (Equiv.refl I) X=c • 1) (i : I) : X i ∈ scalarOrbit 1 := by
  let a := Classical.arbitrary U
  let x (u : U) := Function.update (fun _ : I => a) i u
  let d := ∏ j ∈ Finset.univ.erase i, X j a a
  have pair (u v : U) : X i u v * d=c * (1 : Matrix U U ℂ) u v := by
    have s := congrArg (fun M : Matrix (I → U) (I → U) ℂ => M (x u) (x v)) h
    change (∏ j, X j (x u j) (x v j))=c * (1 : Matrix (I → U) (I → U) ℂ) (x u) (x v) at s
    have q : x u=x v ↔ u=v := ⟨fun e => by simpa [x] using congrFun e i,congrArg x⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Matrix.one_apply,
      show x u i=u by simp [x],show x v i=v by simp [x]] at s
    simp only [q] at s
    rw [Matrix.one_apply,← s]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by simp [x,Finset.mem_erase.mp hj |>.1]
  have hd : d ≠ 0 := by
    intro z
    have t := pair a a
    rw [z,mul_zero,Matrix.one_apply_eq,mul_one] at t
    exact hc t.symm
  refine ⟨c / d,div_ne_zero hc hd,?_⟩
  ext u v
  rw [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div,← pair,mul_div_cancel_right₀ _ hd]

end Holant.Framework.Bundles
