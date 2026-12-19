import Holant.MachinePolar

/-!
# Character correlations on a single coordinate

A nonzero sum of translated ratios forces the ratio to be constant
along the live part of the fiber. The calculation also applies when
some fibers have empty support.
-/

set_option autoImplicit false
namespace Holant.Oracle.Polar

variable {G T K : Type} [AddCommGroup G] [AddCommGroup T] [Fintype T] [Field K]
variable (u : T →+ G) (f : G → K) (x d : G)

def aggregate := ∑ a, f (x+u a)
def inverseMass := ∑ a, (f (x+u a))⁻¹
def corr := ∑ a, ratio f d (x+u a)
def Uniform := ∀ t, f (x+u t) ≠ 0 → ratio f d (x+u t) = ratio f d x

theorem translated (t : T) : aggregate u f (x+u t) = aggregate u f x := by
  apply Fintype.sum_equiv (Equiv.addLeft t)
  intro a
  simp [add_assoc]

theorem correlation :
    (∑ t, corr u f x (d+u t)) = aggregate u f (x+d) * inverseMass u f x := by
  unfold corr inverseMass
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold ratio
  rw [← Finset.sum_div,← div_eq_mul_inv]
  have b : (∑ t, f (x + u a + (d + u t))) = aggregate u f (x+d+u a) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [show x+u a+(d+u t)=x+d+u a+u t by abel]
  rw [b,translated]

variable {f x d} (h : Regular f) (hx : f x ≠ 0)
include h hx

omit [Fintype T] in
theorem Regular.uniform_transport (hd : f (x+d) ≠ 0)
    (hU : Uniform u f x d) {y : G} (hy : f y ≠ 0) : Uniform u f y d := by
  intro t ht
  have m := h.law d (x+u t) x y ((h.parallel _ hy hx).mp ht) hx hy
  rw [show x+u t-x+y=y+u t by abel,hU t ((h.parallel _ hy hx).mp ht),mul_comm (ratio f d x)] at m
  exact mul_right_cancel₀ (div_ne_zero hd hx) m

theorem Regular.uniform_of_corr (hn : corr u f x d ≠ 0) : Uniform u f x d := by
  intro t ht
  apply mul_left_cancel₀ hn
  unfold corr
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Fintype.sum_equiv (Equiv.addRight t)
  intro a
  change ratio f d (x+u a) * ratio f d (x+u t) = ratio f d (x+u (a+t)) * ratio f d x
  rw [map_add]
  by_cases ha : f (x+u a) = 0
  · have hz : f (x+(u a+u t)) = 0 := by
      rw [add_comm (u a),← add_assoc]
      by_contra hz
      exact (h.parallel _ ht hx).mp hz ha
    simp [ratio,ha,hz]
  have m := h.law d (x+u a) x (x+u t) ha hx ht
  rw [show x+u a-x+(x+u t)=x+(u a+u t) by abel] at m
  exact m.symm

theorem Regular.sum_rule (hd : f (x+d) ≠ 0) (hU : Uniform u f x d)
    {y : G} (hy : f y ≠ 0) :
    aggregate u f (y+d) = ratio f d y * aggregate u f y := by
  unfold aggregate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [show y+d+u a=y+u a+d by abel]
  by_cases he : f (y+u a) = 0
  · rw [h.zero hx hd he,he,mul_zero]
  rw [← h.uniform_transport u hx hd hU hy a he,ratio,div_mul_cancel₀ _ he]

end Holant.Oracle.Polar
