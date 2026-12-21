import Holant.BinaryFactors
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Fintype.BigOperators

/-! The three-bundle test is multiplicative. Each bundle may use an
independent numbering of the tuples of its local indices. -/
set_option autoImplicit false
noncomputable section

namespace Holant.BinaryFactors
open Marginal
open scoped Classical

private theorem sum_product {J X : Type} [Fintype J] [Fintype X]
    {A : J → Type} [∀ j, Fintype (A j)]
    (u : X ≃ (∀ j, A j)) (f : ∀ j, A j → ℂ) :
    (∑ x, ∏ j, f j (u x j)) = ∏ j, ∑ a, f j a := by
  rw [Fintype.prod_sum (κ := A) f]
  exact Fintype.sum_equiv u _ _ fun _ => rfl

private theorem sum_product_pair {J X Y : Type} [Fintype J] [Fintype X] [Fintype Y]
    {A B : J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
    (u : X ≃ (∀ j, A j)) (v : Y ≃ (∀ j, B j)) (f : ∀ j, A j → B j → ℂ) :
    (∑ x, ∑ y, ∏ j, f j (u x j) (v y j)) = ∏ j, ∑ a, ∑ b, f j a b := by
  rw [Fintype.prod_sum (κ := A) (fun j a => ∑ b, f j a b)]
  exact Fintype.sum_equiv u _ _ fun x => sum_product v (fun j b => f j (u x j) b)

/-- Joint and one-sided contractions factor over the local tensors.
Thus equality of the two contractions on every factor gives equality
on their product, even if some factor is zero. -/
theorem pass_product {J X Y Z : Type} [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    {A B C : J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)] [∀ j, Fintype (C j)]
    (T : Tensor X Y Z) (t : ∀ j, Tensor (A j) (B j) (C j))
    (u : X ≃ (∀ j, A j)) (v : Y ≃ (∀ j, B j)) (w : Z ≃ (∀ j, C j))
    (h : ∀ j, Pass (t j))
    (e : ∀ x y z, T x y z = ∏ j, t j (u x j) (v y j) (w z j)) :
    Pass T := by
  have hj (y : Y) (z : Z) (s : Y) (r : Z) :
      joint T y z s r = ∏ j, joint (t j) (v y j) (w z j) (v s j) (w r j) := by
    simp only [joint,e,star_prod,← Finset.prod_mul_distrib]
    exact sum_product u fun j x => t j x (v y j) (w z j) * star (t j x (v s j) (w r j))
  have hf (y s : Y) : first T y s = ∏ j, first (t j) (v y j) (v s j) := by
    simp only [first,hj]
    exact sum_product w fun j z => joint (t j) (v y j) z (v s j) z
  have hs (z r : Z) : second T z r = ∏ j, second (t j) (w z j) (w r j) := by
    simp only [second,hj]
    exact sum_product v fun j y => joint (t j) y (w z j) y (w r j)
  intro y z s r
  calc
    lhs T y z s r = ∏ j, lhs (t j) (v y j) (w z j) (v s j) (w r j) := by
      simp only [lhs,hf,hj,hs,← Finset.prod_mul_distrib]
      exact sum_product_pair v w fun j i k =>
        first (t j) (v y j) i * joint (t j) i (w z j) (v s j) k * second (t j) k (w r j)
    _ = ∏ j, rhs (t j) (v y j) (w z j) (v s j) (w r j) :=
      Finset.prod_congr rfl fun j _ => h j _ _ _ _
    _ = rhs T y z s r := by
      symm
      simp only [rhs,hf,hj,hs,← Finset.prod_mul_distrib]
      exact sum_product_pair v w fun j i k =>
        second (t j) (w z j) k * joint (t j) (v y j) k i (w r j) * first (t j) i (v s j)

end Holant.BinaryFactors
