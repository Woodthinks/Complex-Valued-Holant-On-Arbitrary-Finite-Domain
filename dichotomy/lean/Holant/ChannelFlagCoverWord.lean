import Holant.ChannelFlagCoverFixed

/-!
# Pulling back a packed operator along a cover

An incidence permutation assigns each local port to a sheet of
its edge. The resulting coordinate reindexing interchanges the
action, factors all coefficients, and adds the weights.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

namespace Cover

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]


variable {B : Type} [Fintype B] [DecidableEq B]
    (π : C × Bool → Equiv.Perm B)

def place : B × C × Bool ≃ (B × C) × Bool where
  toFun q := ((π q.2 q.1,q.2.1),q.2.2)
  invFun q := ((π (q.1.2,q.2)).symm q.1.1,q.1.2,q.2)
  left_inv q := by simp
  right_inv q := by simp

def pages : Word (B × C) D ≃ (B → Word C D) where
  toFun x b i := x (place π (b,i))
  invFun y r := y ((place π).symm r).1 ((place π).symm r).2
  left_inv x := by funext a; simp
  right_inv y := by funext b i; simp

def copy (f : Tensor K C D) : Tensor K (B × C) D := fun x => ∏ b, f (pages π x b)

omit [DecidableEq C] [Fintype D] [DecidableEq D] [DecidableEq B] in
theorem weight_sum (u : B × C → D → ℝ) (x : Word (B × C) D) :
    weight u x = ∑ b : B, ∑ i : C × Bool, signed i.2 (u (π i b,i.1) (pages π x b i)) := by
  rw [weight,← (place π).sum_comp,Fintype.sum_prod_type]
  rfl

omit [DecidableEq C] [Fintype D] [DecidableEq D] [DecidableEq B] in
theorem weight_raised (w : C → D → ℝ) (x : Word (B × C) D) :
    weight (raised w) x = ∑ b, weight w (pages π x b) :=
  weight_sum π (raised w) x

omit [DecidableEq C] [DecidableEq B] in
theorem kernel_spread (g : Physical.Group K C D) (x y : Word (B × C) D) :
    kernel (spread B g) x y = ∏ b, kernel g (pages π x b) (pages π y b) := by
  rw [kernel,← (place π).prod_comp,Fintype.prod_prod_type]
  rfl

theorem copy_act (g : Physical.Group K C D) (f : Tensor K C D) :
    act (spread B g) (copy π f) = copy π (act g f) := by
  funext x
  rw [act,copy]
  simp only [act,Fintype.prod_sum]
  refine Fintype.sum_equiv (pages π) _ _ fun y => ?_
  rw [prod_mul_distrib,kernel_spread]
  rfl

variable {f : Tensor K C D} {w : C → D → ℝ}

omit [DecidableEq C] [Fintype D] [DecidableEq D] [DecidableEq B] in
theorem copy_safe (h : Safe f w) : Safe (copy π f) (raised w) := by
  intro x hx
  rw [weight_raised π]
  exact sum_nonpos fun b _ => h _ (fun e => hx (prod_eq_zero (mem_univ b) e))

omit [DecidableEq C] [Fintype D] [DecidableEq D] [DecidableEq B] in
theorem reflect_fixed [Nonempty B] (h : Fixed (copy π f) (raised w)) : Fixed f w := by
  intro x hx
  let y := (pages π).symm (fun _ => x)
  have hy : pages π y = fun _ => x := (pages π).apply_symm_apply _
  have e : copy π f y ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => by rw [hy]; exact hx
  have hw := h _ e
  rw [weight_raised π,hy,sum_const,card_univ,nsmul_eq_mul] at hw
  exact (mul_eq_zero.mp hw).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)


end Cover

end Packed

end Holant.Channel.Filtration