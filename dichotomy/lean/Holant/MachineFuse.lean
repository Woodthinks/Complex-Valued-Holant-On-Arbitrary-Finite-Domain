import Holant.ClassicalLink

/-!
# Multiplication of two virtual matrix lines

Reversing the two dual positions, inserting the ordinary evaluation
wire and tracing out the middle pair turns the two outer products of
matrix entries into the outer product of the product matrix.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Link

open Matrix Channel Mixing Triangle
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

theorem close_entry {Y : Type} [Fintype Y] [DecidableEq Y]
    (M : Op (Y × (X × X))) (a b : Y) :
    left (M * ((1 : Op Y) ⊗ₖ wire X)) a b = ∑ i, ∑ j, M (a,(j,j)) (b,(i,i)) := by
  rw [left,Matrix.of_apply]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,wire,
    Matrix.of_apply,Matrix.one_apply,delta]
  simp [mul_ite]
  rw [Finset.sum_comm]

def fuse (M : Op ((X × X) × (X × X))) :=
  left (M.submatrix (swap X) (swap X) * ((1 : Op (X × X)) ⊗ₖ wire X))

theorem fuse_entry (M : Op ((X × X) × (X × X))) (a b : X × X) :
    fuse M a b = ∑ i, ∑ j, M ((a.1,j),(j,a.2)) ((b.1,i),(i,b.2)) := by
  rw [fuse,close_entry]
  rfl

theorem fuse_product (M N : Op X) : fuse (outer M ⊗ₖ outer N) = outer (M * N) := by
  ext a b
  rw [fuse_entry,pair_formula]
  change (∑ i, ∑ j, (M a.1 j * N j a.2) * star (M b.1 i * N i b.2)) =
    (M * N) a.1 a.2 * star ((M * N) b.1 b.2)
  simp only [Matrix.mul_apply,star_sum,Finset.sum_mul,Finset.mul_sum]

theorem fuse_scaled (c : ℂ) (M : Op ((X × X) × (X × X))) :
    fuse (c • M) = c • fuse M := by
  ext
  simp only [Matrix.smul_apply,smul_eq_mul,fuse_entry,Finset.mul_sum]

end Holant.Pauli.Link
