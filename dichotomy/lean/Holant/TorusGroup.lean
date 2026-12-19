import Holant.WeightStable
import Holant.TorusRational

/-! Combining repeated coordinates into their common weight labels. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X Y D : Type} [Fintype X] [Fintype Y]

theorem combine (a : X → Y) (b : Y → D) (p : X → ℝ) (d : D) :
    marginal (b ∘ a) p d = marginal b (marginal a p) d := by
  rw [marginal,marginal]
  have e (y) : (if b y = d then marginal a p y else 0) =
      ∑ x, if b y = d then (if a x = y then p x else 0) else 0 := by
    by_cases h : b y = d <;> simp [h,marginal]
  simp only [e,Function.comp_apply]
  rw [Finset.sum_comm (s := (univ : Finset Y))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (a x) (mem_univ _)]
  · simp
  intro y _ hy
  simp [Ne.symm hy]

theorem restrict {P : X → Prop} [DecidablePred P] (a : X → D) (p : X → ℝ) (h : ∀ x, ¬P x → p x = 0)
    (d : D) :
    marginal (fun x : Subtype P => a x) (fun x => p x) d = marginal a p d := by
  rw [marginal,marginal,← Fintype.sum_subtype_add_sum_subtype (p := P)
    (f := fun x => if a x = d then p x else 0)]
  rw [eq_comm,add_eq_left]
  exact sum_eq_zero fun i _ => by simp [h i i.property]

theorem homogeneous (a : X → D) (p : X → ℝ) (c : ℝ) (d : D) :
    marginal a (fun x => c * p x) d = c * marginal a p d := by
  simp only [marginal,Finset.mul_sum]
  exact sum_congr rfl fun x _ => by split <;> simp

theorem factor (a : X → D) (p : X → ℝ) (q : D → ℝ) (d : D) :
    marginal a (fun x => p x * q (a x)) d = marginal a p d * q d := by
  simp only [marginal,Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  split
  · next h => rw [h]
  simp

theorem recover_mean (a : X → D) (p : X → ℝ) (hp : ∀ x, 0 < p x)
    (u v : X → ℝ) (q : D → ℝ) (hq : ∀ x, v x = q (a x))
    (he : ∀ d, marginal a (fun x => p x * u x) d = marginal a (fun x => p x * v x) d) :
    mean a p u = v := by
  have hv : mean a p v = v := by
    rw [show v = q ∘ a from funext hq]
    exact mean_fix a p hp _
  exact (show mean a p u = mean a p v from funext fun x => by
    change cond a p u _ = cond a p v _
    rw [cond,cond,he]).trans hv

end Holant.Weight
