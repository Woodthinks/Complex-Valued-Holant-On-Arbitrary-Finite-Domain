import Framework.GluingFamily
import Framework.Rows

/-! Local operators followed by a permutation of bundles. The product contracts independently over the intermediate word, giving the wreath product law. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Bundles
open Matrix

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable {σ τ : Equiv.Perm I} {X Y : I → Matrix U U ℂ}

def wire (σ : Equiv.Perm I) (X : I → Matrix U U ℂ) : Matrix (I → U) (I → U) ℂ :=
  Matrix.of fun x y => ∏ i, X i (x i) (y (σ i))

omit [DecidableEq U] in
theorem product (σ τ : Equiv.Perm I) (X Y : I → Matrix U U ℂ) :
    wire σ X * wire τ Y=wire (σ.trans τ) (fun i => X i * Y (σ i)) := by
  ext x y
  rw [mul_apply]
  change (∑ z : I → U, (∏ i, X i (x i) (z (σ i))) * ∏ i, Y i (z i) (y (τ i)))=
    ∏ i, ∑ u : U, X i (x i) u * Y (σ i) u (y (τ (σ i)))
  rw [Fintype.prod_sum]
  let e := Equiv.arrowCongr σ.symm (Equiv.refl U)
  apply Fintype.sum_equiv e
  intro z
  rw [← Equiv.prod_comp σ (fun i => Y i (z i) (y (τ i))),← Finset.prod_mul_distrib]
  rfl

omit [DecidableEq I] [Fintype U] in
theorem identity : wire (Equiv.refl I) (fun _ => (1 : Matrix U U ℂ))=1 := by
  ext x y
  rw [Matrix.one_apply]
  change (∏ i, (1 : Matrix U U ℂ) (x i) (y i))=_
  by_cases h : x=y
  · subst y
    rw [ite_eq_left rfl]
    exact Finset.prod_eq_one (fun i _ => Matrix.one_apply_eq _)
  obtain ⟨i,t⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [t])

def back (σ : Equiv.Perm I) (X : I → Matrix U U ℂ) (i : I) := (X (σ.symm i))⁻¹

theorem right (σ : Equiv.Perm I) (h : ∀ i, IsUnit (X i)) :
    wire σ X * wire σ.symm (back σ X)=1 := by
  rw [product,Equiv.self_trans_symm]
  suffices (fun i => X i * back σ X (σ i))=fun _ => 1 by rw [this,identity]
  funext i
  rw [back,Equiv.symm_apply_apply,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (h i))]

theorem unit (σ : Equiv.Perm I) (h : ∀ i, IsUnit (X i)) : IsUnit (wire σ X) :=
  IsUnit.of_mul_eq_one _ (right σ h)

omit [Fintype U] [DecidableEq U] [DecidableEq I] in
theorem scale (σ : Equiv.Perm I) (X : I → Matrix U U ℂ) (c : I → ℂ) :
    wire σ (fun i => c i • X i)=(∏ i, c i) • wire σ X := by
  ext; simp [wire,Finset.prod_mul_distrib]

end Holant.Framework.Bundles
