import Framework.Diagonal

/-! The charge of a transfer subtracts the charge at the input.
This statement quantifies over individual ordinary diagrams. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Holant.Framework.Letters
open Matrix Charge Structure
variable {I D : Type} [Fintype I] [Fintype D] (S : Letters D I)

def ends (i j : I) := fun c : Bool => if c then S.τ j else i

theorem difference [DecidableEq I] (i j : I) :
    total S.τ (S.ends i j) = letter S.τ i - letter S.τ j := by
  simp only [total,Fintype.sum_bool,ends,↓reduceIte,Bool.false_eq_true,
    opposite _ S.inv,sub_eq_add_neg,add_comm]

theorem end_cap (j : I) (v : D) : S.w (S.τ j) * S.V (S.τ j) v=S.U v j := by
  rw [V,of_apply,← mul_assoc,mul_inv_cancel₀ (S.nz _),one_mul,S.inv]

variable [DecidableEq D] {F : Alphabet D}

theorem read_bend (G : Diagram F Bool) (i j : I) :
    S.coords (bend G) i j = S.w (S.τ j) * S.read (S.ends i j) G.eval := by
  rw [S.read_apply,← (Equiv.boolArrowEquivProd D).symm.sum_comp,Fintype.sum_prod_type,
    coords,Matrix.mul_assoc,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.prod_bool]
  change S.V i u * (bend G u v * S.U v j) =
    S.w (S.τ j) * (S.V (S.τ j) v * S.V i u * bend G u v)
  rw [← mul_assoc,← mul_assoc,← mul_assoc,S.end_cap]
  ring

variable {S} [DecidableEq I]

theorem Projectors.test (p : S.Projectors F) (i j : I) :
    (∃ M ∈ ordinary F, S.coords M i j ≠ 0) ↔
      letter S.τ i - letter S.τ j ∈ S.charges F := by
  rw [← S.difference,← p.nonzero]
  constructor
  · rintro ⟨M,⟨G,rfl⟩,h⟩
    rw [S.read_bend] at h
    exact ⟨_,right_ne_zero_of_mul h⟩
  · rintro ⟨G,h⟩
    exact ⟨_,⟨G,rfl⟩,by rw [S.read_bend];exact mul_ne_zero (S.nz _) h⟩

theorem Projectors.criterion (p : S.Projectors F) :
    (∀ M ∈ ordinary F, M ∈ LinearMap.range S.diagMap) ↔
      ∀ i j, i ≠ j → letter S.τ i - letter S.τ j ∉ S.charges F := by
  constructor
  · intro h i j n t
    obtain ⟨M,m,b⟩ := (p.test i j).mpr t
    exact b ((S.range_iff M).mp (h M m) _ _ n)
  intro h M m
  apply (S.range_iff M).mpr
  intro i j n
  by_contra b
  exact h i j n ((p.test i j).mp ⟨M,m,b⟩)

end Holant.Framework.Letters
