import Holant.WeightMean

/-!
# A local estimate for sums of one-position functions

Successively subtract the conditional expectations. Each step kills one
summand, preserves all the remaining spaces and at most doubles the
weighted absolute sum. This estimate avoids reconstructing conditional
distributions from multivariate generating functions.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X J D : Type} [Fintype X]

variable [Fintype D] (ℓ : J → X → D) (p : X → ℝ) (U : J → Submodule ℝ (X → ℝ))

structure Invariant : Prop where
  pos : ∀ x, 0 ≤ p x
  fixes : ∀ i u, u ∈ U i → mean (ℓ i) p u = u
  preserves : ∀ i j u, u ∈ U j → mean (ℓ i) p u ∈ U j

def rate : ℕ → ℝ
  | 0 => 0
  | n+1 => 2 * rate n + 1

theorem rate_nonneg (n : ℕ) : 0 ≤ rate n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [rate]; positivity

variable {ℓ p U}

theorem Invariant.control (h : Invariant ℓ p U) (x : X) {d : ℝ} (hd : 0 ≤ d)
    (low : ∀ j, d ≤ marginal (ℓ j) p (ℓ j x)) (s : Finset J)
    (u : J → X → ℝ) (hu : ∀ j ∈ s, u j ∈ U j) :
    d * |(∑ j ∈ s, u j) x| ≤ rate s.card * size p (∑ j ∈ s, u j) := by
  induction s using Finset.induction_on generalizing u with
  | empty => simp [rate]
  | @insert i s hi ih =>
    let y := ∑ j ∈ insert i s, u j
    let A := mean (ℓ i) p
    let w := fun j => u j - A (u j)
    have hw (j) (hj : j ∈ s) : w j ∈ U j := by
      have e := hu j (mem_insert_of_mem hj)
      exact (U j).sub_mem e (h.preserves i j _ e)
    have eq : ∑ j ∈ s, w j = y - A y := by
      dsimp only [y,w]
      rw [sum_insert hi,map_add,map_sum,sum_sub_distrib,
        show A (u i) = u i from h.fixes _ _ (hu _ (mem_insert_self _ _))]
      abel
    have t := ih w hw
    rw [eq] at t
    have m : size p (y - A y) ≤ 2 * size p y :=
      (size_sub p h.pos y _).trans (by rw [two_mul]; exact add_le_add le_rfl (mean_bound (ℓ i) p h.pos y))
    have a : d * |A y x| ≤ size p y :=
      (mul_le_mul_of_nonneg_right (low i) (abs_nonneg _)).trans (mean_point (ℓ i) p h.pos y x)
    have b : |y x| ≤ |(y - A y) x| + |A y x| := by
      simpa only [Pi.add_apply,Pi.sub_apply,sub_add_cancel] using
        abs_add_le ((y - A y) x) (A y x)
    rw [card_insert_of_notMem hi,rate]
    change d * |y x| ≤ _ * size p y
    refine (mul_le_mul_of_nonneg_left b hd).trans ?_
    rw [mul_add]
    refine (add_le_add (t.trans (mul_le_mul_of_nonneg_left m (rate_nonneg _))) a).trans ?_
    exact le_of_eq (by ring)

end Holant.Weight
