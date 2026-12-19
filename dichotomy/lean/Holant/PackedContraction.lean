import Holant.ChannelFlagOrbit

/-! Closed reduction preserves every fully paired contraction in all characteristics. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Packed
open Finset Physical
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def diagonal (x : C → D) : Word C D := fun i => x i.1
def contract (f : Tensor K C D) : K := ∑ x, f (diagonal x)

theorem kernel_diagonal (g : Group K C D) (y : Word C D) :
    ∑ x, kernel g (diagonal x) y = ∏ c, (1 : Matrix D D K) (y (c,true)) (y (c,false)) := by
  simp only [kernel,Fintype.prod_prod_type,Fintype.prod_bool,diagonal,Fiber.entry,
    Bool.false_eq_true,ite_false,ite_true]
  have h (c : C) : (1 : Matrix D D K) (y (c,true)) (y (c,false)) =
      ∑ a, (g c).inv (y (c,true)) a * (g c).val a (y (c,false)) := by
    rw [← Matrix.mul_apply,Units.inv_val]
  simp_rw [h]
  rw [Fintype.prod_sum]

theorem contract_act (g : Group K C D) (f : Tensor K C D) : contract (act g f) = contract f := by
  calc
    _ = contract (act 1 f) := by
      simp only [contract,act]
      rw [sum_comm,sum_comm (f := fun x y => kernel (1 : Group K C D) (diagonal x) y * f y)]
      simp only [← sum_mul,kernel_diagonal]
    _ = _ := by rw [act_one]

omit [DecidableEq D] in
theorem contract_grade (w : C → D → ℝ) (f : Tensor K C D) :
    contract (grade f w) = contract f := by
  have h (x : C → D) : weight w (diagonal x) = 0 := by
    simp [weight,Fintype.sum_prod_type,diagonal,signed]
  simp [contract,grade,h]

theorem Orbit.contract_eq {f z : Tensor K C D} (h : Orbit f z) : contract z = contract f := by
  obtain ⟨g,rfl⟩ := h
  exact contract_act _ _

theorem Step.contract_eq {f z : Tensor K C D} (h : Step f z) : contract z = contract f := by
  obtain ⟨g,w,_,rfl⟩ := h
  rw [contract_grade,contract_act]

theorem Below.contract_eq {f z : Tensor K C D} (h : Below f z) : contract z = contract f := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact e.contract_eq.trans ih

end Holant.Channel.Filtration.Packed
