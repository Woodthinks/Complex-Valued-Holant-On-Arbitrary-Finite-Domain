import Framework.ObservableTests

/-! A cut in a closed composite can be moved across either of its two input tensors. The formulas use the bilinear form on a boundary and require no conjugation. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Observed
open Spaces

variable {D A B C : Type} [Fintype D] [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

def turn (x : Table D (A ⊕ B)) : Table D (B ⊕ A) :=
  fun y => x (y ∘ Equiv.sumComm A B)

theorem decomposition (x y : Table D (A ⊕ B)) :
    test x y=∑ u : A → D, ∑ v : B → D, x (Sum.elim u v)*y (Sum.elim u v) := by
  rw [test,← (Equiv.sumArrowEquivProdArrow A B D).symm.sum_comp,Fintype.sum_prod_type]
  rfl

omit [Fintype D] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem switch (x : Table D (A ⊕ B)) (a : A → D) (b : B → D) :
    turn x (Sum.elim b a)=x (Sum.elim a b) := by
  apply congrArg x
  funext i
  cases i <;> rfl

omit [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] in
theorem change_sides (x : Table D (A ⊕ B)) (y : Table D (A ⊕ C)) :
    pair y x=turn (pair x y) := by
  funext i
  apply Finset.sum_congr rfl
  intro z _
  exact mul_comm _ _

theorem cut_left (x : Table D (A ⊕ B)) (y : Table D (A ⊕ C)) (z : Table D (B ⊕ C)) :
    test (pair x y) z=test x (pair (turn y) (turn z)) := by
  rw [decomposition,decomposition]
  simp only [pair,switch,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (A → D)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  rfl

theorem cut_right (x : Table D (A ⊕ B)) (y : Table D (A ⊕ C)) (z : Table D (B ⊕ C)) :
    test (pair x y) z=test y (pair (turn x) z) := by
  rw [decomposition,decomposition]
  simp only [pair,switch,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (A → D)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

end Holant.Framework.Observed
