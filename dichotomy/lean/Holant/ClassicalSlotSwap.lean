import Holant.ClassicalSlot

/-!
# Physical transposition of a tensor factor

The sum of opposite matrix units is invariant under internal unitary
changes of coordinates. Its entry formula exchanges exactly the
specified coordinates and leaves the complementary positions alone.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

open Center

variable {X A B C D Z : Type} [Fintype X] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D] [Fintype Z] [DecidableEq X] [DecidableEq A]
  [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq Z]

def flipGate (e : X ≃ X) : Op X :=
  Matrix.of fun x y => if e x = y then 1 else 0

omit [DecidableEq A] [Fintype A] in
theorem flip_mul (e : X ≃ X) (M : Matrix X A ℂ) (x : X) (a : A) :
    (flipGate e * M) x a = M (e x) a := by
  simp [Matrix.mul_apply,flipGate]

omit [DecidableEq A] [Fintype A] in
theorem mul_flip (e : X ≃ X) (M : Matrix A X ℂ) (a : A) (x : X) :
    (M * flipGate e) a x = M a (e.symm x) := by
  simp [Matrix.mul_apply,flipGate,← Equiv.eq_symm_apply]

theorem flip_flip (e f : X ≃ X) :
    flipGate e * flipGate f = flipGate (e.trans f) := by
  ext a b
  rw [flip_mul]
  rfl

def swapLeft (A B : Type) : (A × B) × (A × B) ≃ (A × B) × (A × B) where
  toFun p := ((p.2.1,p.1.2),(p.1.1,p.2.2))
  invFun p := ((p.2.1,p.1.2),(p.1.1,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def swapRight (A B : Type) : (A × B) × (A × B) ≃ (A × B) × (A × B) where
  toFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  invFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype B] in
theorem units_left :
    (∑ a : A, ∑ d : A, (Matrix.single a d 1 ⊗ₖ (1 : Op B)) ⊗ₖ
      (Matrix.single d a 1 ⊗ₖ (1 : Op B))) = flipGate (swapLeft A B) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨i,j⟩,⟨k,l⟩⟩
  simp [flipGate,swapLeft,Matrix.sum_apply,Matrix.single_apply,Matrix.one_apply,ite_and]
  split_ifs <;> simp_all

omit [DecidableEq X] [Fintype X] in
theorem opposite (U : Matrix X (A × B) ℂ) :
    expand (U ⊗ₖ U) (flipGate (swapLeft A B)) =
    ∑ a : A, ∑ d : A, (action U (Matrix.single a d 1)) ⊗ₖ
      (action U (Matrix.single d a 1)) := by
  rw [← units_left]
  simp only [expand_sum,expand_pair,action_apply]

theorem commute (U : Matrix X A ℂ) :
    flipGate (Equiv.prodComm X X) * (U ⊗ₖ U) =
      (U ⊗ₖ U) * flipGate (Equiv.prodComm A A) := by
  ext ⟨a,b⟩ ⟨i,j⟩
  rw [flip_mul,mul_flip]
  exact mul_comm _ _

end Slot

end Holant.Pauli

