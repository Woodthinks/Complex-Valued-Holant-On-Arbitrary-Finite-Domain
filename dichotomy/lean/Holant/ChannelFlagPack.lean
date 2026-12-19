import Holant.ChannelFlagPacked

/-!
# Intertwining local and packed actions

A single word assigns a physical state to every incidence. Its weight
adds over vertices and its coefficient factors over vertices. In
particular local safe gradings commute with packing.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


def layout (D : Type) : Packed.Word C D ≃ ∀ v, I v → D where
  toFun x v i := x (pin ⟨v,i⟩)
  invFun z a := z (pin.symm a).1 (pin.symm a).2
  left_inv x := funext fun _ => congrArg x (pin.apply_symm_apply _)
  right_inv z := funext fun v => funext fun i =>
    congrArg (fun a : Σ v, I v => z a.1 a.2) (pin.symm_apply_apply ⟨v,i⟩)

variable [Fintype W] [Fintype C]

def pack (f : Input K D I) : Packed.Tensor K C D :=
  fun x => ∏ v, f v (layout pin D x v)

omit [Fintype D] [DecidableEq D] [∀ v, DecidableEq (I v)] in
theorem sum_weight (w : C → D → ℝ) (x : Packed.Word C D) :
    Packed.weight w x = ∑ v, degree pin w v (layout pin D x v) := by
  rw [Packed.weight,← pin.sum_comp,Fintype.sum_sigma]
  rfl

omit [∀ v, DecidableEq (I v)] in
theorem kernel (g : Group K C D) (x y : Packed.Word C D) :
    Packed.kernel g x y = ∏ v, ∏ i, Fiber.entry (g (edge pin v i)) (dual pin v i)
      (layout pin D x v i) (layout pin D y v i) := by
  rw [Packed.kernel,← pin.prod_comp,Fintype.prod_sigma]
  rfl

theorem pack_act [DecidableEq C] (g : Group K C D) (f : Input K D I) :
    pack pin (Many.Local.act pin g f) = Packed.act g (pack pin f) := by
  funext x
  rw [pack,Packed.act]
  unfold Many.Local.act
  rw [Fintype.prod_sum,← (layout pin D).sum_comp]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib,kernel pin]
  rfl

variable {f : Input K D I} {w : C → D → ℝ}

omit [Fintype D] [DecidableEq D] [∀ v, DecidableEq (I v)] in
theorem pack_safe (h : Safe pin f w) : Packed.Safe (pack pin f) w := by
  intro x hx
  rw [sum_weight pin]
  exact sum_nonpos fun v _ => h v _ (fun he => hx (prod_eq_zero (mem_univ v) he))

omit [Fintype D] [DecidableEq D] [∀ v, DecidableEq (I v)] in
theorem pack_fixed (h : Fixed pin f w) : Packed.Fixed (pack pin f) w := by
  intro x hx
  rw [sum_weight pin]
  exact sum_eq_zero fun v _ => h v _ (fun he => hx (prod_eq_zero (mem_univ v) he))

omit [Fintype D] [DecidableEq D] [∀ v, DecidableEq (I v)] in
theorem pack_grade (h : Safe pin f w) :
    pack pin (grade pin f w) = Packed.grade (pack pin f) w := by
  funext x
  by_cases he : ∀ v, degree pin w v (layout pin D x v) = 0
  · simp only [Packed.grade,sum_weight pin,sum_const_zero,ite_true,pack,grade,he]
  obtain ⟨v,hv⟩ := not_forall.mp he
  have hm : pack pin (grade pin f w) x = 0 := prod_eq_zero (mem_univ v) (by simp [grade,hv])
  rw [hm,Packed.grade]
  split
  · rename_i hz
    by_contra hn
    have hp (u : W) : degree pin w u (layout pin D x u) ≤ 0 :=
      h u _ (fun he => hn (prod_eq_zero (mem_univ u) he).symm)
    have hl : Packed.weight w x < 0 := by
      rw [sum_weight pin]
      exact sum_neg' (fun u _ => hp u) ⟨v,mem_univ v,(hp v).lt_of_ne hv⟩
    exact hl.ne hz
  · rfl

omit [Fintype D] [DecidableEq D] [∀ v, DecidableEq (I v)] in
theorem pack_graded (h : Graded pin p f) : Packed.Graded p (pack pin f) := by
  obtain ⟨z,hz,hf⟩ := h
  exact ⟨z,hz,pack_fixed pin hf⟩


end Physical

end Holant.Channel.Filtration