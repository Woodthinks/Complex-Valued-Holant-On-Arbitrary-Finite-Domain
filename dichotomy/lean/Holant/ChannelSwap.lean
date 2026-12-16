import Holant.ChannelTransfer

/-!
# Lifting the spectator transfer through the quantum swap

A common spectator transfer over a full central class has a swap on the
shared quantum indices. Multiplication cancels the two swaps in its Gram
matrix. A product factorization would restrict to one on the spectator
by holding both shared indices at the same label.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open scoped Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]

def swapExtend (I : Type) [DecidableEq I] (T : Op (X × X)) : Op ((I × X) × (I × X)) :=
  Matrix.of fun p q => if p.1.1 = q.2.1 ∧ p.2.1 = q.1.1
    then T (p.1.2,p.2.2) (q.1.2,q.2.2) else 0

def straightExtend (I : Type) [DecidableEq I] (T : Op (X × X)) : Op ((I × X) × (I × X)) :=
  Matrix.of fun p q => if p.1.1 = q.1.1 ∧ p.2.1 = q.2.1
    then T (p.1.2,p.2.2) (q.1.2,q.2.2) else 0

omit [Fintype I] [Fintype X] in
theorem swapExtend_star (T : Op (X × X)) :
    (swapExtend I T)ᴴ = swapExtend I Tᴴ := by
  ext ⟨⟨i,a⟩,⟨j,b⟩⟩ ⟨⟨k,c⟩,⟨l,d⟩⟩
  simp only [swapExtend,Matrix.of_apply,Matrix.conjTranspose_apply,apply_ite star,star_zero]
  by_cases hil : i = l
  · subst l
    simp [eq_comm]
  · simp [hil,Ne.symm hil]

theorem swapExtend_mul (T U : Op (X × X)) :
    swapExtend I T * swapExtend I U = straightExtend I (T * U) := by
  ext ⟨⟨i,a⟩,⟨j,b⟩⟩ ⟨⟨k,c⟩,⟨l,d⟩⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,swapExtend,straightExtend,Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · by_cases hik : i = k <;> by_cases hjl : j = l <;>
      simp [hik,hjl,ite_mul,mul_ite]
  · intro u _ hu
    simp [Ne.symm hu]

omit [Fintype I] [Fintype X] in
theorem straightExtend_one [DecidableEq X] : straightExtend I (1 : Op (X × X)) = 1 := by
  ext ⟨⟨i,a⟩,⟨j,b⟩⟩ ⟨⟨k,c⟩,⟨l,d⟩⟩
  simp [straightExtend,Matrix.one_apply,ite_and]
  split_ifs <;> simp_all

variable [DecidableEq X]

theorem swapExtend_invertible {T : Op (X × X)} (h : IsUnit T) : IsUnit (swapExtend I T) := by
  obtain ⟨U,rfl⟩ := h
  refine ⟨⟨swapExtend I U.val,swapExtend I (U⁻¹).val,?_,?_⟩,rfl⟩
  · rw [swapExtend_mul, Units.mul_inv, straightExtend_one]
  · rw [swapExtend_mul, Units.inv_mul, straightExtend_one]

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem straightExtend_product {T : Op (X × X)} (i : I)
    (h : ProductOperator (straightExtend I T)) : ProductOperator T := by
  obtain ⟨P,Q,hp⟩ := h
  refine ⟨P.submatrix (Prod.mk i) (Prod.mk i), Q.submatrix (Prod.mk i) (Prod.mk i), ?_⟩
  ext ⟨a,b⟩ ⟨c,d⟩
  have he := congrArg (fun M : Op ((I × X) × (I × X)) => M ((i,a),(i,b)) ((i,c),(i,d))) hp
  simpa only [straightExtend,Matrix.of_apply,Matrix.submatrix_apply,Matrix.kronecker_apply,
    and_self,↓reduceIte] using he

/-- A self-adjoint invertible transfer whose Gram matrix does not factor. -/
def GramObstruction (M : Op (X × X)) : Prop :=
  M.IsHermitian ∧ IsUnit M ∧ ¬ProductOperator (Mᴴ * M)

theorem swapExtend_obstruction (i : I) {T : Op (X × X)} (hp : T.PosDef)
    (ht : ¬ProductOperator T) : GramObstruction (swapExtend I T) := by
  refine ⟨?_,swapExtend_invertible hp.isUnit,?_⟩
  · rw [Matrix.IsHermitian,swapExtend_star,hp.isHermitian.eq]
  · intro h
    rw [swapExtend_star,swapExtend_mul] at h
    exact ht (product_of_product_gram hp.posSemidef (straightExtend_product i h))

end Holant.Channel