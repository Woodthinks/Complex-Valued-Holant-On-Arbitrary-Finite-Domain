import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Piecewise

/-!
# Factoring a disjoint collection of rank-one cuts

Each candidate factor can be separated on its own cut. Successively
resetting the pair coordinates to a common nonzero reference proves
that all these factorizations hold simultaneously, with exactly one
remaining function on the untouched coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.CutProduct

variable {X J k : Type} [Field k] [DecidableEq J] {D : J → Type}
  {f : X → (∀ j, D j) → k} {W : ∀ j, D j → k}

def Separate (f : X → (∀ j, D j) → k) (W : ∀ j, D j → k) :=
  ∀ i x y z, (∀ j, j ≠ i → y j = z j) → f x y * W i (z i) = f x z * W i (y i)

theorem reset (h : Separate f W) (x : X) (y z : ∀ j, D j) (s : Finset J) :
    f x (s.piecewise y z) * (∏ j ∈ s, W j (z j)) =
      f x z * ∏ j ∈ s, W j (y j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have e := h i x ((insert i s).piecewise y z) (s.piecewise y z)
      (fun j ne => by simp [Finset.piecewise,ne])
    simp only [Finset.piecewise_eq_of_notMem _ _ _ hi,Finset.piecewise_eq_of_mem _ _ _
      (Finset.mem_insert_self _ _)] at e
    rw [Finset.prod_insert hi,Finset.prod_insert hi,← mul_assoc,e,
      mul_right_comm,ih,mul_right_comm,mul_assoc]

variable [Fintype J]

theorem split (h : Separate f W) (z : ∀ j, D j) (hz : ∀ j, W j (z j) ≠ 0)
    (x : X) (y : ∀ j, D j) :
    f x y = (f x z / ∏ j, W j (z j)) * ∏ j, W j (y j) := by
  have e := reset h x y z Finset.univ
  rw [Finset.piecewise_univ] at e
  rw [div_mul_eq_mul_div,eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun j _ => hz j))]
  exact e

end Holant.Oracle.CutProduct
