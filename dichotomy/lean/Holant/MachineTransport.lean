import Holant.ClassicalChart

/-!
# Transport through a local density

A matrix transported from the first slot to the second satisfies a
linear identity on every slice. A single-entry probe gives the converse.
The right-hand variable is transposed in the transport equation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Transport
open Channel Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def Push (R : Op (X × Y)) (D : Op X) (E : Op Y) : Prop :=
  (D ⊗ₖ (1 : Op Y)) * R = ((1 : Op X) ⊗ₖ Eᵀ) * R

omit [DecidableEq X] in
theorem hit_left (R : Op (X × Y)) (D : Op X) (x : X) (a : Y) (y : X) (b : Y) :
    ((D ⊗ₖ (1 : Op Y)) * R) (x,a) (y,b) = ∑ i, D x i * R (i,a) (y,b) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

omit [DecidableEq Y] in
theorem hit_right (R : Op (X × Y)) (E : Op Y) (x : X) (a : Y) (y : X) (b : Y) :
    (((1 : Op X) ⊗ₖ Eᵀ) * R) (x,a) (y,b) = ∑ i, E i a * R (x,i) (y,b) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

omit [DecidableEq X] in
theorem left_test (R : Op (X × Y)) (D : Op X) (Z : Op Y) :
    contraction ((D ⊗ₖ (1 : Op Y)) * R) Z = D * contraction R Z := by
  ext x y
  simp only [contraction,Matrix.of_apply,hit_left]
  simp only [Matrix.mul_apply,Matrix.of_apply,Finset.mul_sum,
    Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (f := fun i b => ∑ a, D x i * (R (i,a) (y,b) * Z a b))]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

omit [DecidableEq Y] in
theorem right_test (R : Op (X × Y)) (E Z : Op Y) :
    contraction (((1 : Op X) ⊗ₖ Eᵀ) * R) Z = contraction R (E * Z) := by
  ext x y
  simp only [contraction,Matrix.of_apply,hit_right]
  simp only [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  ac_rfl

omit [Fintype X] [DecidableEq X] in
theorem probe (R : Op (X × Y)) (x y : X) (a b : Y) :
    contraction R (Matrix.single a b 1) x y = R (x,a) (y,b) := by
  simp [contraction, Matrix.single_apply,ite_and]

theorem tests (R : Op (X × Y)) (D : Op X) (E : Op Y) :
    Push R D E ↔ ∀ Z : Op Y, D * contraction R Z = contraction R (E * Z) := by
  constructor
  · intro h Z
    rw [← left_test,← right_test]
    exact congrArg (fun U => contraction U Z) h
  · intro h
    apply Matrix.ext
    rintro ⟨x,a⟩ ⟨y,b⟩
    rw [← probe ((D ⊗ₖ (1 : Op Y)) * R) x y a b,left_test,h,← right_test,probe]

theorem pure [Fintype Z] (F : Matrix (X × Y) Z ℂ) (D : Op X) (E : Op Y) :
    Push (F * Fᴴ) D E ↔ (D ⊗ₖ (1 : Op Y)) * F = ((1 : Op X) ⊗ₖ Eᵀ) * F := by
  unfold Push
  rw [← sub_eq_zero,← Matrix.sub_mul,Matrix.mul_self_mul_conjTranspose_eq_zero,
    Matrix.sub_mul,sub_eq_zero]

end Holant.Pauli.Transport
