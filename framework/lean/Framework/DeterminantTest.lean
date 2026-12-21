import Framework.Forms
import Holant.Regular

/-! One determinant polynomial tests whether a complex linear solution space contains a unit. The variables are indexed by the dimension, including the zero-dimensional case. -/
set_option autoImplicit false
set_option maxHeartbeats 902000
noncomputable section
namespace Holant.Framework.Forms
open Matrix Module Interpolation

variable {D : Type} [Fintype D] [DecidableEq D] (W : Submodule ℂ (Mat D))
abbrev Vars (W : Submodule ℂ (Mat D)) := Fin (finrank ℂ W)

def fill (x : Vars W → ℂ) : Mat D :=
  ((finBasis ℂ W).equivFun.symm x).val

omit [DecidableEq D] in
theorem filled (x : Vars W → ℂ) : fill W x ∈ W :=
  ((finBasis ℂ W).equivFun.symm x).property

omit [DecidableEq D] in
theorem range_fill : Set.range (fill W)=W := by
  ext A
  constructor
  · rintro ⟨x,rfl⟩;exact filled _ _
  intro a
  refine ⟨(finBasis ℂ W).equivFun ⟨A,a⟩,?_⟩
  rw [fill,LinearEquiv.symm_apply_apply]

theorem regular : Regular (fun x => (fill W x).det) := by
  apply Regular.det
  intro i j
  simp only [fill,Basis.equivFun_symm_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Regular.sum (fun a => (Regular.var a).mul (Regular.const _))

def polynomial : MvPolynomial (Vars W) ℂ := Classical.choose (regular W)

theorem value (x : Vars W → ℂ) : MvPolynomial.eval x (polynomial W)=(fill W x).det :=
  Classical.choose_spec (regular W) x

theorem test : polynomial W≠0 ↔ ∃ A ∈ W, IsUnit A := by
  constructor
  · intro n
    by_contra! h
    apply n
    apply MvPolynomial.funext
    intro x
    rw [value,map_zero]
    have q := h _ (filled W x)
    simpa only [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not] using q
  rintro ⟨A,a,u⟩ k
  obtain ⟨x,rfl⟩ := (show A ∈ Set.range (fill W) by rw [range_fill]; exact a)
  exact ((isUnit_iff_isUnit_det _).mp u).ne_zero (by rw [← value,k,map_zero])

end Holant.Framework.Forms
