import Holant.ManyPoint
import Holant.ManyPort

/-! The two density matrices of an edge are transposes in the wire basis. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix Function Select
variable {C D : Type} [DecidableEq C]

theorem separate_left (a : C) (i : D) (x y : C → D) :
    update (separate (x,y)) (a,false) i = separate (update x a i,y) := by
  funext p
  rcases p with ⟨b,_|_⟩ <;> by_cases h : b = a <;> simp [separate,h]

theorem separate_right (a : C) (i : D) (x y : C → D) :
    update (separate (x,y)) (a,true) i = separate (x,update y a i) := by
  funext p
  rcases p with ⟨b,_|_⟩ <;> by_cases h : b = a <;> simp [separate,h]

variable [Fintype C] [Fintype D] [DecidableEq D] [Nonempty D]

theorem rho_pair {T : Op C D} (h : Balanced T) (a : C) (i j : D) :
    rho (flat T) (a,false) i j = rho (flat T) (a,true) j i := by
  have he := h a (single i j (1:ℂ))
  simp only [stress,pair,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib,sub_eq_zero,
    slot_left,slot_right,mul_ite,mul_zero] at he
  rw [one_formula,one_formula]
  conv_lhs => rw [← separate.sum_comp]
  conv_rhs => rw [← separate.sum_comp]
  simp only [Fintype.sum_prod_type,separate_left,separate_right]
  have hh := congrArg star he
  simp only [star_sum,apply_ite star,star_mul,star_star,star_zero] at hh
  simp only [flat,mul_comm (star _)] at hh ⊢
  exact hh

theorem rho_edge {T : Op C D} (h : Balanced T) (p : C × Bool) :
    (rho (flat T) (opposite p))ᵀ = rho (flat T) p := by
  ext i j
  rcases p with ⟨a,_|_⟩
  · exact (rho_pair h a i j).symm
  · exact rho_pair h a j i

end Holant.Many
