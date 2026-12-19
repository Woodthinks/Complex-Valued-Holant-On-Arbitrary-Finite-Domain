import Holant.ManyBalance

/-! Elementary local actions replace one row or column coordinate. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix Function
variable {C D : Type} [Fintype C] [DecidableEq C] [DecidableEq D]

theorem slot_row (a : C) (i j : D) (x y : C → D) :
    slot a (single i j (1:ℂ)) x y =
      if y = update x a j then (if x a = i then 1 else 0) else 0 := by
  rw [slot_apply]
  by_cases he : y = update x a j
  · subst y
    rw [update_self,Finset.prod_eq_one]
    · simp [single_apply,eq_comm]
    intro u hu
    rw [update_of_ne (Finset.mem_erase.mp hu).1,one_apply_eq]
  rw [ite_eq_right he]
  by_cases hj : y a = j
  · have h : ∃ b, b ≠ a ∧ x b ≠ y b := by
      by_contra! e
      apply he
      funext b
      by_cases hb : b = a
      · subst b; rwa [update_self]
      rw [update_of_ne hb,e b hb]
    obtain ⟨u,hu,hn⟩ := h
    rw [Finset.prod_eq_zero (f := fun i => (1 : Matrix D D ℂ) (x i) (y i)) (Finset.mem_erase.mpr ⟨hu,Finset.mem_univ _⟩)
      (one_apply_ne hn),mul_zero]
  simp [Ne.symm hj]

theorem slot_col (a : C) (i j : D) (x y : C → D) :
    slot a (single i j (1:ℂ)) x y =
      if x = update y a i then (if y a = j then 1 else 0) else 0 := by
  rw [← slot_row a j i y x,slot_apply,slot_apply]
  congr 1
  · simp only [single_apply,and_comm]
  exact Finset.prod_congr rfl fun _ _ => by simp only [one_apply,eq_comm]

variable [Fintype D]

theorem slot_left (a : C) (i j : D) (T : Op C D) (x y : C → D) :
    (slot a (single i j (1:ℂ)) * T) x y = if x a = i then T (update x a j) y else 0 := by
  simp only [mul_apply,slot_row,ite_mul,zero_mul,one_mul,Fintype.sum_ite_eq']

theorem slot_right (a : C) (i j : D) (T : Op C D) (x y : C → D) :
    (T * slot a (single i j (1:ℂ))) x y = if y a = j then T x (update y a i) else 0 := by
  simp only [mul_apply,slot_col,mul_ite,mul_zero,mul_one,Fintype.sum_ite_eq']

end Holant.Many
