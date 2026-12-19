import Holant.ChannelFlagTriangular

/-!
# Natural action on the initial forms

A nonzero contribution never increases the signed weight. Equality
holds precisely on the associated graded pieces. Thus filtered
basis changes preserve admissibility and intertwine initial forms.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]


open Physical (Group)
open Triangular

def Filtered (u v : C → D → ℝ) (g : Group K C D) := ∀ c, Iso (u c) (v c) (g c)

variable {u v z : C → D → ℝ} {g h : Group K C D} {f : Tensor K C D}

namespace Filtered

def core (hg : Filtered u v g) : Group K C D := fun c => (hg c).core

omit [Fintype C] [DecidableEq C] in
theorem inv (hg : Filtered u v g) : Filtered v u g⁻¹ := fun c => (hg c).inv

omit [Fintype C] [DecidableEq C] in
theorem mul (hg : Filtered v z g) (hh : Filtered u v h) : Filtered u z (g*h) :=
  fun c => (hg c).mul (hh c)

omit [DecidableEq C] in
theorem lower (hg : Filtered u v g) {x y : Word C D} (h : kernel g x y ≠ 0) :
    weight v x ≤ weight u y := by
  refine sum_le_sum fun a _ => (hg a.1).entry ?_
  exact fun e => h (prod_eq_zero (mem_univ a) e)

omit [DecidableEq C] in
theorem equal (hg : Filtered u v g) (x y : Word C D) :
    kernel hg.core x y = if weight v x = weight u y then kernel g x y else 0 := by
  by_cases hk : kernel g x y = 0
  · obtain ⟨a,_,ha⟩ := prod_eq_zero_iff.mp hk
    rw [hk,ite_self]
    apply prod_eq_zero (mem_univ a)
    rw [core,(hg a.1).entry_core,ha,ite_self]
  have hl (a : C × Bool) : signed a.2 (v a.1 (x a)) ≤ signed a.2 (u a.1 (y a)) :=
    (hg a.1).entry (fun h => hk (prod_eq_zero (mem_univ a) h))
  by_cases he : weight v x = weight u y
  · rw [ite_eq_left he]
    refine prod_congr rfl fun a _ => ?_
    have e : signed a.2 (v a.1 (x a)) = signed a.2 (u a.1 (y a)) := by
      by_contra ne
      exact he.not_lt (sum_lt_sum (fun b _ => hl b) ⟨a,mem_univ a,(hl a).lt_of_ne ne⟩)
    rw [core,(hg a.1).entry_core,ite_eq_left e]
  · rw [ite_eq_right he]
    by_contra h
    apply he
    refine sum_congr rfl fun a _ => ?_
    by_contra hn
    apply h
    apply prod_eq_zero (mem_univ a)
    rw [core,(hg a.1).entry_core,ite_eq_right hn]

theorem safe (hg : Filtered u v g) (hf : Safe f u) : Safe (act g f) v := by
  intro x hx
  obtain ⟨y,_,h⟩ := exists_ne_zero_of_sum_ne_zero hx
  exact (hg.lower (left_ne_zero_of_mul h)).trans (hf _ (right_ne_zero_of_mul h))

theorem safe_iff (hg : Filtered u v g) : Safe (act g f) v ↔ Safe f u := by
  refine ⟨fun h => ?_,hg.safe⟩
  simpa only [← act_mul,inv_mul_cancel,act_one] using hg.inv.safe h

theorem initial (hg : Filtered u v g) (hf : Safe f u) :
    grade (act g f) v = act hg.core (grade f u) := by
  funext x
  rw [act,grade]
  by_cases hx : weight v x = 0
  · rw [ite_eq_left hx,act]
    refine sum_congr rfl fun y _ => ?_
    rw [hg.equal,hx,grade]
    by_cases h : weight u y = 0
    · simp [h]
    simp only [ite_eq_right h,ite_eq_right (Ne.symm h),mul_zero]
    by_contra h₁
    exact h ((hf y (right_ne_zero_of_mul h₁)).antisymm
      (hx.symm.trans_le (hg.lower (left_ne_zero_of_mul h₁))))
  · rw [ite_eq_right hx]
    symm
    refine sum_eq_zero fun y _ => ?_
    rw [hg.equal,grade]
    by_cases e : weight u y = 0
    · simp [e,hx]
    · simp [e]

end Filtered

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem Fixed.grade_eq (hf : Fixed f u) : grade f u = f := by
  funext x
  by_cases h : f x = 0
  · simp [grade,h]
  · simp [grade,hf x h]

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem Fixed.safe (hf : Fixed f u) : Safe f u := fun x h => (hf x h).le

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem Safe.restrict (hf : Safe f u) (z : C → D → ℝ) : Safe (grade f z) u := by
  intro x hx
  exact hf x fun h => hx (by simp [grade,h])


end Packed

end Holant.Channel.Filtration